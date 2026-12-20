#!/bin/bash
# Run from anywhere. Checkpoints are per module and only exist after exit 0
# for both strict and independent leanchecker invocations.
set -eu
cd "$(dirname "$0")"
mkdir -p pending-accepted
do_unit() {
  m=$1
  test ! -f "pending-accepted/$m" || return 0
  bash replay.sh "$m"
  sha256sum "src/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "pending-accepted/$m"
}
case "${1:-}" in
  physical)
    for ((i=1;i<24;i++)); do do_unit "BandWindow0PhysicalRow$i"; done
    ;;
  exact)
    for ((i=8;i<24;i++)); do do_unit "BandWindow0ExactRow$i"; done
    ;;
  aggregate)
    do_unit BandWindow0ExactAggregate
    do_unit BandWindow0PhysicalAggregate
    ;;
  *) echo 'usage: REPLAY-MISSING.sh physical|exact|aggregate' >&2; exit 2;;
esac
