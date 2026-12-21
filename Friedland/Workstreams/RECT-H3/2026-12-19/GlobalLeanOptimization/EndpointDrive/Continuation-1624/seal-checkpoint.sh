#!/usr/bin/env bash
set -euo pipefail
S=$(dirname "$(realpath "$0")")
cd "$S"
mkdir -p Archives
# Use after workers have stopped or handed the stage back. Never compile
# an accepted source: this audits the source/object/log hash chain only.
python3 audit-checkpoint.py > ACCEPTANCE.tsv.tmp
mv ACCEPTANCE.tsv.tmp ACCEPTANCE.tsv
for work in BAND D8 D8Mixed Endpoints G29 G9 Higher; do
  [[ -d "$work" ]] || continue
  archive="Archives/$work-1624.tar.gz"
  tar --sort=name --mtime='@0' --owner=0 --group=0 --numeric-owner \
    --exclude='*-checkpoint' --exclude='CHECKPOINT-CUTOFF' --exclude='*.tar.gz' --exclude='*.tar.gz.part*' \
    -cf - "$work" | gzip -n > "$archive.tmp"
  gzip -t "$archive.tmp"
  mv "$archive.tmp" "$archive"
done
sha256sum Archives/*.tar.gz > ARCHIVE-SHA256SUMS
