#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Copyright (C) 2024-2025 formalsec

# Download the pre-built cvc5 static libraries into prebuilt/cvc5-<os>-<arch>.
#
# The Linux release tarballs ship these objects, so a plain `dune build` skips
# compiling cvc5, LibPoly and CaDiCaL. Running this script is only needed when
# working from a git checkout, where prebuilt/ is git-ignored. The release
# tarballs contain both Linux architectures (see --all).
#
# Only Linux on x86_64 and arm64 is supported; the build falls back to the
# vendored sources everywhere else.

set -euo pipefail

version="1.4.1"
force=0
requested_archs=()

say() { printf 'cvc5: %s\n' "$*" >&2; }
die() { printf 'cvc5: error: %s\n' "$*" >&2; exit 1; }

usage() {
  cat <<'EOF'
Usage: scripts/fetch-cvc5.sh [options]

Download the pre-built cvc5 static libraries into prebuilt/cvc5-<os>-<arch>,
where the build picks them up on Linux.

Options:
  --arch ARCH  architecture to fetch: x86_64 or arm64 (default: this machine's;
               may be given several times)
  --all        fetch both x86_64 and arm64 (used for the release tarballs)
  --force      re-download even if the archive is already populated
  -h, --help   show this help

Supported platforms: Linux on x86_64 and arm64. Elsewhere cvc5 is built from
the vendored sources.
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
  --arch)
    shift
    [ $# -gt 0 ] || die "--arch needs a value"
    requested_archs+=("$1")
    ;;
  --arch=*) requested_archs+=("${1#*=}") ;;
  --all) requested_archs+=(x86_64 arm64) ;;
  --force) force=1 ;;
  -h | --help)
    usage
    exit 0
    ;;
  *)
    usage >&2
    die "unknown argument '$1'"
    ;;
  esac
  shift
done

case "$(uname -s)" in
Linux) os="Linux" ;;
*) die "pre-built cvc5 libraries are only available on Linux; build cvc5 from the vendored sources instead" ;;
esac

if [ ${#requested_archs[@]} -eq 0 ]; then
  case "$(uname -m)" in
  x86_64 | amd64) requested_archs+=(x86_64) ;;
  arm64 | aarch64) requested_archs+=(arm64) ;;
  *) die "no pre-built cvc5 for architecture '$(uname -m)'; build cvc5 from the vendored sources instead" ;;
  esac
fi

# Normalise and de-duplicate the requested architectures.
archs=()
for arch in "${requested_archs[@]}"; do
  case "$arch" in
  x86_64 | amd64) arch="x86_64" ;;
  arm64 | aarch64) arch="arm64" ;;
  *) die "no pre-built cvc5 for architecture '$arch' (supported: x86_64, arm64)" ;;
  esac
  case " ${archs[*]-} " in *" $arch "*) continue ;; esac
  archs+=("$arch")
done

# The release bundles are built against glibc and cannot be linked on musl
# systems such as Alpine; there the vendored build is used instead.
if ! { command -v getconf >/dev/null 2>&1 && getconf GNU_LIBC_VERSION >/dev/null 2>&1; } &&
  ! ldd --version 2>&1 | grep -i 'GNU libc' >/dev/null 2>&1; then
  die "there is no pre-built cvc5 for this C library (the bundles are glibc builds); cvc5 will be built from the vendored sources"
fi

# SHA-256 of the release assets, as reported by the GitHub API.
sha256_for() {
  case "$version/$1" in
  1.4.1/cvc5-Linux-x86_64-static.zip) echo 2f8efe58fe27ba7bccbb504533f690b9312d69da14192712460e4a19231f02a1 ;;
  1.4.1/cvc5-Linux-arm64-static.zip) echo 0939d2c47612391af49b6113edeef92352f46839f6b16cb2521eaf7c673cbc82 ;;
  *) return 1 ;;
  esac
}

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{ print $1 }'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{ print $1 }'
  else
    openssl dgst -sha256 "$1" | awk '{ print $NF }'
  fi
}

repo_root="$(cd "$(dirname "$0")/.." && pwd)"
work=""
trap '[ -z "$work" ] || rm -rf "$work"' EXIT

fetch_arch() {
  local arch="$1"
  local asset="cvc5-${os}-${arch}-static.zip"
  local dest="$repo_root/prebuilt/cvc5-$os-$arch"
  local expected actual inner entry url

  expected="$(sha256_for "$asset")" || die "no pinned SHA-256 for $asset"
  url="https://github.com/cvc5/cvc5/releases/download/cvc5-$version/$asset"

  if [ -f "$dest/lib/libcvc5.a" ] && [ "$force" -eq 0 ]; then
    say "prebuilt/cvc5-$os-$arch is already populated (use --force to refresh)"
    return 0
  fi

  command -v curl >/dev/null 2>&1 || die "curl is required to download cvc5"
  command -v unzip >/dev/null 2>&1 || die "unzip is required to extract the cvc5 archive"
  [ -n "$work" ] || work="$(mktemp -d "${TMPDIR:-/tmp}/ocaml-cvc5.XXXXXX")"

  say "downloading $url"
  curl -fsSL --retry 3 --connect-timeout 20 -o "$work/$asset" "$url" ||
    die "failed to download $url"

  actual="$(sha256_of "$work/$asset")"
  if [ "$actual" != "$expected" ]; then
    die "checksum mismatch for $asset
  expected: $expected
  actual:   $actual"
  fi

  rm -rf "${work:?}/out"
  unzip -q "$work/$asset" -d "$work/out" || die "failed to extract $asset"
  inner="$(find "$work/out" -mindepth 1 -maxdepth 1 -type d -print -quit)"
  [ -n "$inner" ] || die "unexpected layout in $asset"

  # Keep only the headers and the static libraries the bindings link against;
  # the bundle also contains the cvc5 binary, JNI bindings, shared libraries,
  # cmake files and so on.
  for entry in "$inner"/*; do
    case "$(basename "$entry")" in
    include | lib) ;;
    *) rm -rf "$entry" ;;
    esac
  done
  for entry in "$inner"/lib/*; do
    case "$(basename "$entry")" in
    libcvc5.a | libcadical.a | libpicpoly.a | libpicpolyxx.a | libmpfr.a) ;;
    *) rm -rf "$entry" ;;
    esac
  done

  rm -rf "$dest"
  mkdir -p "$repo_root/prebuilt"
  mv "$inner" "$dest"
  say "cvc5 $version libraries extracted to prebuilt/cvc5-$os-$arch"
}

for arch in "${archs[@]}"; do
  fetch_arch "$arch"
done
