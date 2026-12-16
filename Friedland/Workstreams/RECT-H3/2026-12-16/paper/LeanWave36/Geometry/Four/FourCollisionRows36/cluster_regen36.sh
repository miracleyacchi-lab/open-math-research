#!/bin/bash
set -eu
here=$PWD
work=$(mktemp -d)
cp crossed35.py cluster35.py cluster_split35.py cluster_rows35.py Crossed4_24_32.json "$work/"
(
 cd "$work"
 python3 crossed35.py 4 24 32 6
 python3 cluster35.py 4 24 32
 python3 cluster_split35.py 4 24 32 53 138
 sed -i '1i import CollisionChunk35' Crossed4_24_32Data.lean
 sed -i 's/(anchor data/(localLink data/g' Crossed4_24_32Data.lean
 sed -i 's/ : test data/ : localRow data/g' Crossed4_24_32Test.lean
 python3 cluster_rows35.py
 for f in Crossed*.lean; do cmp "$f" "$here/$f"; done
 echo "Reproduced files: $(ls Crossed*.lean | wc -l)"
)
