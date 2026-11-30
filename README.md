[![Build badge](https://github.com/formalsec/ocaml-cvc5/actions/workflows/build.yml/badge.svg)](https://github.com/formalsec/ocaml-cvc5/actions) [![MIT](https://img.shields.io/github/license/formalsec/ocaml-cvc5)](LICENSE) ![Platform](https://img.shields.io/badge/platform-linux%20%7C%20macos-lightgrey)

ocaml-cvc5
===============================================================================

OCaml bindings for the [cvc5] Satisfiability Modulo Theories (SMT) solver

## Installation

### Opam

---
- Install [opam](https://opam.ocaml.org/doc/Install.html).
- Bootstrap the OCaml compiler:

```sh
opam init
opam switch create 5.2.0 5.2.0
```

- Install cvc5's OCaml bindings:

```sh
opam install cvc5
```
:warning:   Installation via Opam is only available for Linux systems.

### Build from source

---
- Clone the complete source tree:

```sh
git clone --recurse-submodules https://github.com/formalsec/ocaml-cvc5
```

- Install the library dependencies:

```sh
cd ocaml-cvc5
opam install . --deps-only
```

- Build and test:

```sh
dune build
dune runtest
```

- Install cvc5's OCaml bindings on your path by running:

```sh
dune install
```

### Faster builds on Linux

---

Linux release tarballs ship pre-built cvc5 libraries for both x86_64 and arm64
in `prebuilt/` (`prebuilt/cvc5-Linux-x86_64` and `prebuilt/cvc5-Linux-arm64`),
so a plain `dune build` links those instead of compiling cvc5, LibPoly and
CaDiCaL, which takes several minutes. On every other platform, or when no
matching directory exists, cvc5 is built from the vendored sources in
`vendor/` as usual.

If you are working from a git clone, you can populate `prebuilt/` yourself:

```sh
scripts/fetch-cvc5.sh         # the libraries for this machine's architecture
scripts/fetch-cvc5.sh --all   # both x86_64 and arm64 (as the release tarballs do)
dune build                    # uses prebuilt/ on Linux, vendor/ elsewhere
```

`prebuilt/` is git-ignored, and nothing is downloaded during `dune build`
itself. The pre-built libraries are only used on Linux (x86_64 or arm64), when
they match the current architecture and when they actually link on the host:
the cvc5 release bundles are glibc builds, so on musl systems (e.g. Alpine) or
against an older libc the vendored build is used automatically. Use `--force`
to refresh the directory when the pinned cvc5 version changes.

Note that the opam package builds from source: `prebuilt/` is not part of the
tagged sources that opam-repository uses.

## Examples

Run examples with:

```sh
dune exec -- examples/toy.exe  #replace toy with any other example
```

## Development

### Creating a new release

```sh
# Create a new tag and push it to github
git tag -a TAG
git push -u origin TAG

# Wait for CI to create a new release and then run publish script
./scripts/publish.sh
```

To run the publish script you need to install `opam-publish` and create a
github token with the scopes `repo` and `workflow`. You can then set this token
to the env var `export OPAM_PUBLISH_GH_TOKEN=ghp_...`.

[cvc5]: https://github.com/cvc5/cvc5
