# Packed selector and cached third-axis verifier

Optional reusable verifier, separate from the current eight-row proof. No
particular rank certificate or empirical speedup is asserted by this packet.

The older packed selector check compared label bit t in each lane, for every
(q,t). Here each lane is one complete coefficient word. The verifier checks
each row q against that coefficient tree, including zero padding through
2^depth, without a label loop. For t < r ≤ W = e c, one shift, a sparse AND and
a multiplication select all such bits. The previous XOR fold gives the same
arm contribution (pick_eq); zero padding eliminates the extra lanes. The
cached inverse is checked by label and Z against the scattered third factor
once per label. row_sound reconstructs the exact former packed row identity.
direct_grid discharges the corresponding product argument to labels_grid;
the hypotheses are the explicit Boolean certificates and printed size bounds,
not a private subspace or rank oracle. The selector input comparisons drop
from e*r*(2^du + 2^dv) to e*(2^du + 2^dv). The final product still involves
e*r terms, and expanded literals have a cost. No wall-clock gain is claimed.

Lean 4.33.1; mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the imports listed in DEPENDENCIES.json first, including PackedDigit,
PackedLaneFold18, PackedLaneDirect19, PackedLabelsThin19 and PackedLabelsGrid.
In a clean directory with those available via LEAN_PATH:

```sh
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
while IFS= read -r m; do
  lean -j1 -M3850 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done < ORDER
```

Replay here checks the indicated modules against their imports only, not a
fresh kernel replay of all dependencies or an official submission.
