#!/bin/bash
# Execute only after current Next1160 runner ended/stopped at a guard boundary.
set -euo pipefail
o=h3-publish-2018/G29/Next1160
p=h3-publish-2123/G29
test ! -e "$p/Next1160"
t=$(mktemp)
python "$o/seal.py" | tee "$t"
read -r archive _ < "$t"
payload=${archive%.tar.gz}
(cd "$payload" && sha256sum -c SHA256SUMS >/dev/null)
(cd "$o" && sha256sum -c "$(basename "$archive").sha256")
cp -a "$payload" "$p/Next1160"
cp "$archive" "$archive.sha256" "$p/"
rm "$t"
