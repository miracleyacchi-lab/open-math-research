#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
bash verifyExtra.sh hash
python3 audit109.py
python3 submit/archivecheck.py
case "${1:-replay}" in
  hash) exit 0 ;;
  replay)
    source ./env
    lean --version | grep -F '4.33.1'
    for m in U2Lemma810 U2WholeLow U2Linked77 U2Wider48 U2ShortRegular U2Advance109 U2Assembly77 U2Front109; do
      leanchecker -v "$m"
    done ;;
  all)
    bash verifyU2.sh replay
    bash verifyExtra.sh replay ;;
  *) echo 'bash verify109.sh [hash|replay|all]' >&2; exit 2 ;;
esac
