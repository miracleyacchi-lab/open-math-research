#!/bin/bash
set -euo pipefail
R=$PWD; D=$R/h3-1012-centered; O=$R/h3-publish-1012/Recovery/Centered
name=$1; shift; p=()
for m; do p+=("$m.accepted"); done
python3 "$R/h3-publish-0330/Operations/seal_batch.py" --root "$D/Verified" --environment-record ENV.md --out "$O/$name.tar.gz" "${p[@]}"
