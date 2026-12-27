#!/bin/sh
set -eu
cd "$(dirname "$0")"
head -n 10 Cache40C.sha256 | sha256sum -c -
tmp=$(mktemp ./cache40C.XXXXXX)
trap 'rm -f "$tmp"' EXIT
cat H3_Cache40C.zip.seg0[0-9] > "$tmp"
test "$(sha256sum "$tmp" | cut -d ' ' -f1)" = "b29d8691d51c14474236232dec9289fdd5defbeff89bce8654231d6d20ec6f85"
if test -e H3_Cache40C.zip; then cmp "$tmp" H3_Cache40C.zip; else mv "$tmp" H3_Cache40C.zip; fi
sha256sum -c Cache40C.sha256
