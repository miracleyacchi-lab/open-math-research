This supplement records a separate kernel replay on the named, built
modules, not a fresh rebuild of all imported mathlib files, and not the
official checker. SOURCE_SHA256 and BINARY_SHA256 refer to the corresponding
files in the source and local build paths. With the recorded project
imports, Lean 4.33.1 and pinned mathlib on LEAN_PATH, replay with:
```sh
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
while read -r m; do leanchecker -v "$m" || exit; done < ORDER
```
