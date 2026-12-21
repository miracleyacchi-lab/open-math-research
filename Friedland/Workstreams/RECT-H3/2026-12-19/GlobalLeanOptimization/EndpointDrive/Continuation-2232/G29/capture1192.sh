#!/bin/bash
# Execute only after current Next1192 runner ended/stopped at a guard boundary.
set -euo pipefail
o=h3-publish-2123/G29/Next1192
p=h3-publish-2232/G29
test ! -e "$p/Next1192"
t=$(mktemp)
python "$o/seal.py" | tee "$t"
read -r archive _ < "$t"
payload=${archive%.tar.gz}
(cd "$payload" && sha256sum -c SHA256SUMS >/dev/null)
(cd "$o" && sha256sum -c "$(basename "$archive").sha256")
cp -a "$payload" "$p/Next1192"
cp "$archive" "$archive.sha256" "$p/"
rm "$t"
