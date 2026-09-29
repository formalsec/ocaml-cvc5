#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (C) 2024-2025 formalsec

# Materialise the cvc5 libraries used by the bindings inside dune's build
# directory.
#
# On Linux, if prebuilt/cvc5 contains a complete static cvc5 installation
# (which is what scripts/fetch-cvc5.sh produces and what the release tarballs
# ship), its libraries are used as-is. In every other case cvc5, LibPoly and
# CaDiCaL are built from the sources in vendor/.
#
# Outputs:
#   lib{cvc5,cadical,picpoly,picpolyxx}_impl.a
#   dll{cvc5,cadical,picpoly,picpolyxx}_impl.so
#   cvc5_export.h
#   cvc5_cxx_flags.sexp
#   cvc5_c_library_flags.sexp
#
# The archives are named with an "_impl" suffix on purpose: dune always adds
# "-L." to the link line, so an archive named "libcvc5.a" here would shadow the
# real one and break the link.

set -euo pipefail

say() { printf 'cvc5: %s\n' "$*" >&2; }
die() { printf 'cvc5: error: %s\n' "$*" >&2; exit 1; }

CXX="${CXX:-g++}"
build_root="$(pwd -P)"
work="$(mktemp -d "${TMPDIR:-/tmp}/ocaml-cvc5.XXXXXX")"
trap 'rm -rf "$work"' EXIT

jobs="${CVC5_JOBS:-}"
if [ -z "$jobs" ]; then
  if command -v opam >/dev/null 2>&1 && opam var jobs >/dev/null 2>&1; then
    jobs="$(opam var jobs)"
  elif command -v nproc >/dev/null 2>&1; then
    jobs="$(nproc)"
  elif command -v sysctl >/dev/null 2>&1; then
    jobs="$(sysctl -n hw.ncpu)"
  else
    jobs=2
  fi
fi

# --------------------------------------------------------------------------
# Shared helpers
# --------------------------------------------------------------------------

# Dune makes rule outputs read-only once the rule has run, so remove them
# before writing new ones. This also handles read-only files copied from a
# fetched bundle.
clean_outputs() {
  rm -f libcvc5_impl.a libcadical_impl.a libpicpoly_impl.a libpicpolyxx_impl.a \
    libmpfr_impl.a \
    dllcvc5_impl.so dllcadical_impl.so dllpicpoly_impl.so dllpicpolyxx_impl.so \
    dllmpfr_impl.so \
    cvc5_export.h cvc5_cxx_flags.sexp cvc5_c_library_flags.sexp
}

empty_archive() { ar cr "$1"; }

empty_dll() {
  : >"$work/empty.cpp"
  "$CXX" -shared "$work/empty.cpp" -o "$1" 2>/dev/null ||
    "$CXX" -dynamiclib "$work/empty.cpp" -o "$1"
}

# Static builds of cvc5 may or may not have been compiled with MPFR support.
# (Avoid `grep -q` here: it closes the pipe early and trips pipefail.)
needs_mpfr() {
  nm -u "$1" 2>/dev/null | grep 'mpfr_' >/dev/null
}

# Shared objects for the bytecode runtime, built from the static archives.
# Each dll gets a soname so that the chained dlls record a plain name in
# DT_NEEDED, and an $ORIGIN runpath so that they find each other once
# installed next to each other.
build_dlls() {
  local extra_flags=("$@")
  if [ "$(uname -s)" = Darwin ]; then
    # Apple's linker has no --whole-archive / --soname / $ORIGIN; use
    # -force_load and let the dylibs resolve sibling symbols at load time.
    bash scripts/mk_shared_lib.sh dllcadical_impl.so libcadical_impl.a \
      "${extra_flags[@]}"
    bash scripts/mk_shared_lib.sh dllpicpoly_impl.so libpicpoly_impl.a \
      "${extra_flags[@]}"
    bash scripts/mk_shared_lib.sh dllpicpolyxx_impl.so libpicpolyxx_impl.a \
      ./dllpicpoly_impl.so "${extra_flags[@]}"
    bash scripts/mk_shared_lib.sh dllcvc5_impl.so libcvc5_impl.a \
      ./dllcadical_impl.so ./dllpicpoly_impl.so ./dllpicpolyxx_impl.so \
      ./libmpfr_impl.a "${extra_flags[@]}"
    return
  fi
  local rpath=(-Wl,-rpath,'$ORIGIN')
  "$CXX" -shared -fPIC -Wl,-soname,dllcadical_impl.so "${rpath[@]}" \
    -o dllcadical_impl.so \
    -Wl,--whole-archive libcadical_impl.a -Wl,--no-whole-archive \
    "${extra_flags[@]}"
  "$CXX" -shared -fPIC -Wl,-soname,dllpicpoly_impl.so "${rpath[@]}" \
    -o dllpicpoly_impl.so \
    -Wl,--whole-archive libpicpoly_impl.a -Wl,--no-whole-archive \
    "${extra_flags[@]}"
  "$CXX" -shared -fPIC -Wl,-soname,dllpicpolyxx_impl.so "${rpath[@]}" \
    -o dllpicpolyxx_impl.so \
    -Wl,--whole-archive libpicpolyxx_impl.a -Wl,--no-whole-archive \
    ./dllpicpoly_impl.so "${extra_flags[@]}"
  "$CXX" -shared -fPIC -Wl,-soname,dllcvc5_impl.so "${rpath[@]}" \
    -o dllcvc5_impl.so \
    -Wl,--whole-archive libcvc5_impl.a -Wl,--no-whole-archive \
    ./dllcadical_impl.so ./dllpicpoly_impl.so ./dllpicpolyxx_impl.so \
    ./libmpfr_impl.a \
    "${extra_flags[@]}"
}

# --------------------------------------------------------------------------
# Pre-built cvc5 (Linux only)
# --------------------------------------------------------------------------

# Print the pre-built cvc5 prefix if it looks complete.
prebuilt_prefix() {
  local dir="$1" name
  [ -f "$dir/include/cvc5/cvc5.h" ] || return 1
  [ -f "$dir/include/cvc5/cvc5_export.h" ] || return 1
  for name in cvc5 cadical picpoly picpolyxx; do
    [ -f "$dir/lib/lib${name}.a" ] || return 1
  done
  printf '%s\n' "$dir"
}

# The release bundles are built against glibc, so they do not link on musl
# systems (Alpine) or against an older libc. Only use them if a probe program
# actually links; otherwise the vendored build is used.
prebuilt_links() {
  local dir="$1"
  local sources=(
    "$dir/lib/libcvc5.a"
    "$dir/lib/libcadical.a"
    "$dir/lib/libpicpoly.a"
    "$dir/lib/libpicpolyxx.a"
  )
  cat >"$work/probe.cpp" <<'EOF'
#include <cvc5/cvc5.h>
int main()
{
  cvc5::TermManager* tm = new cvc5::TermManager();
  delete tm;
  return 0;
}
EOF
  if [ -f "$dir/lib/libmpfr.a" ] && needs_mpfr "$dir/lib/libcvc5.a"; then
    sources+=("$dir/lib/libmpfr.a")
  fi
  "$CXX" -std=c++17 -I"$dir/include" "$work/probe.cpp" "${sources[@]}" \
    -lgmp -pthread -ldl -lm -o "$work/probe" >"$work/prebuilt-link.log" 2>&1
}

use_prebuilt() {
  local dir="$1" name
  local link_flags=(-lgmp)
  say "using the pre-built cvc5 libraries in $dir"
  clean_outputs
  for name in cvc5 cadical picpoly picpolyxx; do
    cp "$dir/lib/lib${name}.a" "lib${name}_impl.a"
  done
  cp "$dir/include/cvc5/cvc5_export.h" cvc5_export.h
  # cvc5's release bundles are built with MPFR support. Bundle that archive
  # too, so that the installed cvc5.cmxa only refers to libraries shipped in
  # the package (plus gmp, provided by conf-gmp) and never to the build
  # directory or to an mpfr development installation.
  if [ -f "$dir/lib/libmpfr.a" ] && needs_mpfr "$dir/lib/libcvc5.a"; then
    cp "$dir/lib/libmpfr.a" libmpfr_impl.a
  else
    empty_archive libmpfr_impl.a
  fi
  empty_dll dllmpfr_impl.so
  printf '(-I%s/include)\n' "$dir" >cvc5_cxx_flags.sexp
  printf '(%s)\n' "${link_flags[*]}" >cvc5_c_library_flags.sexp
  build_dlls "${link_flags[@]}"
}

# --------------------------------------------------------------------------
# Building the vendored sources
# --------------------------------------------------------------------------

# SymFPU uses NULL without including <cstddef>. Some libstdc++ versions pull
# the definition in transitively, others (e.g. GCC 12 on Debian 12) do not,
# which makes cvc5's SymFPU version probe and the build fail with
# "'NULL' was not declared in this scope".
patch_symfpu_headers() {
  local header
  for header in \
    vendor/symfpu/applications/implementations.h \
    vendor/symfpu/core/add.h \
    vendor/symfpu/core/convert.h \
    vendor/symfpu/core/operations.h; do
    [ -f "$header" ] || continue
    grep -q '#include <cstddef>' "$header" && continue
    { printf '#include <cstddef>\n'; cat "$header"; } >"$header.tmp" &&
      mv "$header.tmp" "$header"
  done
}

build_vendor() {
  if [ ! -f vendor/cvc5/CMakeLists.txt ]; then
    die "no pre-built cvc5 in prebuilt/cvc5 and the vendored sources are missing; run scripts/fetch-cvc5.sh or 'git submodule update --init --recursive'"
  fi

  clean_outputs
  local cmake_type="${CMAKE_BUILD_TYPE:-Release}"
  local gmp_prefix=""
  gmp_prefix="$(pkg-config --variable=prefix gmp 2>/dev/null || true)"

  # cvc5 looks for <cadical/cadical.hpp> and <poly/poly.h>, but the vendored
  # sources keep those headers under different directory names. Provide a
  # "faked" include tree instead of renaming directories in the source copy.
  local deps_include="$build_root/deps_include"
  rm -rf "$deps_include"
  mkdir -p "$deps_include"
  ln -sfn "$build_root/vendor/cadical/src" "$deps_include/cadical"

  say "building CaDiCaL from vendor/cadical"
  (
    cd vendor/cadical
    CXXFLAGS=-fPIC ./configure
    make -j "$jobs"
  )
  cp vendor/cadical/build/libcadical.a libcadical_impl.a

  say "building LibPoly from vendor/libpoly"
  (
    cd vendor/libpoly
    local libpoly_flags=()
    if [ "$(uname -s)" = Darwin ]; then
      libpoly_flags=(
        "-DCMAKE_CXX_FLAGS=-Wno-deprecated-literal-operator -Wno-unknown-warning-option"
      )
    fi
    cmake -B build \
      -DCMAKE_BUILD_TYPE="$cmake_type" \
      -DCMAKE_POSITION_INDEPENDENT_CODE=ON \
      "${libpoly_flags[@]}"
    make -C build -j "$jobs"
  )
  cp vendor/libpoly/build/src/libpicpoly.a libpicpoly_impl.a
  cp vendor/libpoly/build/src/libpicpolyxx.a libpicpolyxx_impl.a
  ln -sfn "$build_root/vendor/libpoly/include" "$deps_include/poly"

  patch_symfpu_headers

  say "building cvc5 from vendor/cvc5"
  (
    cd vendor/cvc5
    sed -i.bak 's/set(CMAKE_FIND_LIBRARY_SUFFIXES .a)/set(CMAKE_FIND_LIBRARY_SUFFIXES .so .dylib .a)/' CMakeLists.txt
    rm -f CMakeLists.txt.bak
    export CMAKE_INCLUDE_PATH="$deps_include:$build_root/vendor"
    export CMAKE_LIBRARY_PATH="$build_root/vendor/libpoly/build/src:$build_root/vendor/cadical/build"
    CFLAGS=-fPIC CXXFLAGS=-fPIC ./configure.sh unrestricted --static --no-mpfr \
      -DCaDiCaL_INCLUDE_DIR="$deps_include" \
      ${gmp_prefix:+-DCMAKE_PREFIX_PATH="$gmp_prefix"}
    make -C build -j "$jobs" cvc5
  )
  cp vendor/cvc5/build/src/libcvc5.a libcvc5_impl.a
  cp vendor/cvc5/build/include/cvc5/cvc5_export.h cvc5_export.h
  # cvc5 is built with --no-mpfr here, so the archive is only a placeholder
  # that keeps the dune stanza identical for both paths.
  empty_archive libmpfr_impl.a
  empty_dll dllmpfr_impl.so

  printf '(-I%s/vendor/cvc5/include)\n' "$build_root" >cvc5_cxx_flags.sexp
  printf '(-lgmp)\n' >cvc5_c_library_flags.sexp
  build_dlls -lgmp
}

# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

# Only Linux is supported by the pre-built libraries, and they are stored per
# platform so that a release tarball made on x86_64 is never used on arm64.
os=""
case "$(uname -s)" in
Linux) os=Linux ;;
esac
arch=""
case "$(uname -m)" in
x86_64 | amd64) arch=x86_64 ;;
arm64 | aarch64) arch=arm64 ;;
esac

if [ -n "$os" ] && [ -n "$arch" ]; then
  prebuilt_dir="prebuilt/cvc5-$os-$arch"
  if prefix="$(prebuilt_prefix "$build_root/$prebuilt_dir")"; then
    if prebuilt_links "$prefix"; then
      use_prebuilt "$prefix"
      exit 0
    fi
    say "ignoring $prebuilt_dir: it is a glibc build and does not link on this system"
    say "building cvc5 from the vendored sources instead"
  fi
  if [ -f "$build_root/$prebuilt_dir/include/cvc5/cvc5.h" ]; then
    say "ignoring $prebuilt_dir: it does not contain a complete static cvc5 installation"
  fi
fi

build_vendor
