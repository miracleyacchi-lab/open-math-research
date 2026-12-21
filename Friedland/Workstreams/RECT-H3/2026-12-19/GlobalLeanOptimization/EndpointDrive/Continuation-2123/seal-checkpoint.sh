#!/usr/bin/env bash
set -euo pipefail
S=$(dirname "$(realpath "$0")")
cd "$S"
mkdir -p Archives
# Use after workers have stopped or handed the stage back. Never compile
# an accepted source: this audits the source/object/log hash chain only.
python3 audit-checkpoint.py > ACCEPTANCE.tsv.tmp
{ cat ../h3-publish-2018/ACCEPTANCE.tsv; tail -n +2 ../h3-publish-2018/REUSED.tsv; } > BASELINE.tsv.tmp
python3 split-baseline.py BASELINE.tsv.tmp ACCEPTANCE.tsv.tmp .
rm BASELINE.tsv.tmp
rm ACCEPTANCE.tsv.tmp
for work in BAND D8 D8Mixed Endpoints Audit G29 G9 General Representative PaperD8 LatestFixed; do
  [[ -d "$work" ]] || continue
  archive="Archives/$work-2123.tar.gz"
  tar --sort=name --mtime='@0' --owner=0 --group=0 --numeric-owner \
    --exclude='__pycache__' --exclude='kernel-regular' --exclude='*-checkpoint' --exclude='CHECKPOINT-CUTOFF' --exclude='*.tar.gz' --exclude='*.tar.gz.part*' \
    -cf - "$work" | gzip -n > "$archive.tmp"
  gzip -t "$archive.tmp"
  mv "$archive.tmp" "$archive"
done
sha256sum Archives/*.tar.gz > ARCHIVE-SHA256SUMS
