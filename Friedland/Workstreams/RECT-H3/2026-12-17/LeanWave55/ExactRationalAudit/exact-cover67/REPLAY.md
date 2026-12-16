# Reproduction

Run in this directory with Python 3.12 (tested 3.12.16), standard library, assertions enabled, git and a repository containing both pinned commits in DEPENDENCIES.md. A checked-out branch need not be changed. The scripts only read pinned objects via git show; the proposed patch is checked in memory rather than applied to the repository.

    set -euo pipefail
    repo=/path/to/open-math-research
    sha256sum -c SHA256SUMS
    python3 -B replay.py "$repo" | diff -u replay.log -
    python3 -B compare.py "$repo" | diff -u compare.log -
    python3 -B audit.py "$repo" | diff -u audit.log -

The first Python command is the direct corrected numerical witness. The second rechecks older subdivisions. The third is the optional, slower historical floating-point diagnostic, including another run of the second. Only that diagnostic intentionally evaluates the historical non-rational code path. Do not pass -O or enable PYTHONOPTIMIZE. No Lean build is part of this packet.
