#!/usr/bin/env bash
set -euo pipefail
pins=${1:?pin manifest, path prefix adjusted}
out=${2:?absolute destination for the 9 exact extra modules}
sha256sum -c --quiet "$pins"
mkdir -p "$out"
while IFS= read -r line; do
    hash=${line%% *}
    path=${line#*  }
    name=${path##*/}
    if [[ ! -e "$out/$name" ]]; then
        ln "$path" "$out/$name" || cp -- "$path" "$out/$name"
    fi
    [[ ! -L "$out/$name" ]]
    printf '%s  %s\n' "$hash" "$out/$name" | sha256sum -c --quiet -
done <"$pins"
