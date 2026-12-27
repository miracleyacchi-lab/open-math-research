#!/bin/sh
set -eu
cd "$(dirname "$0")"
for part in *.part000; do
 [ -f "$part" ] || continue
 name=$(echo "$part"|sed 's/.part000$//')
 if [ ! -e "$name" ]; then
 tmp=$(mktemp ./.restore-XXXXXX)
 cat "$name".part[0-9][0-9][0-9] > "$tmp"
 grep -Fqx "$(sha256sum "$tmp"|cut -d' ' -f1)  $name" batch*.sha256 || { rm "$tmp"; exit 1; }
 mv "$tmp" "$name"
 fi
done
sha256sum -c batch*.sha256
