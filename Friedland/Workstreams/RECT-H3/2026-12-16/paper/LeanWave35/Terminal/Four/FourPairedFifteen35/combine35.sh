#!/bin/bash
set -eu
{
  echo "import PairFirst34"
  for bc in 12_18 13_26; do grep '^import Paired' "Paired4_${bc}Grid.lean"; done
  for bc in 12_18 13_26; do grep -v '^import' "Paired4_${bc}Grid.lean"; done
  cat PairedEnd35.suffix
} > PairFinal35.lean
