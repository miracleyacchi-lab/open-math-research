# Direct owner discount for arbitrary leading rate

## What was verified

For **all** integers j ≥ 2 and q ≥ 6, [All.seed](Sources/PairFamilyReal39.lean) constructs

    NatRealized (j+1) (j*(q-1)+1) q (j*(q-1)) 0 0 (j+1).

The proof reads the actual velocity columns, shows the annihilating tensor vanishes and transports surjectivity by explicit finite reindexing. [MATHEMATICS.md](MATHEMATICS.md) is the original paper argument, retained unchanged; its statement about not yet having compiled the construction describes when it was written, not the present compilation of that seed.

The Lean proof now goes through `Discount.packet`, `Discount.full_grid` and `Discount.triple_grid` in [PairFamilyChart39](Sources/PairFamilyChart39.lean). Only ordinary compilation was run for the new modules, with warning-as-error and theorem-level axiom reports restricted to propext, Classical.choice and Quot.sound (or a subset).

The grid application requires a ≥ j+1, b ≥ j(q−1)+1 and the payment for each packet in a common R. In particular the exact slope theorem uses strict dimensions, q dividing c and qR=j(q−1)c. The mixed theorem uses the explicit prices, width interval and total owner bill in its statement. These are sufficient conditions, not unrestricted rectangular H3. [INTERVAL_ENVELOPE.md](INTERVAL_ENVELOPE.md) derives a search-free allocation criterion and three exact ratio layers on paper. These corollaries are **not** counted as Lean-checked here.

## Restore and replay

The fixed base is `98bcf2e624747418074a81e8ec6bb9d6e604ff41` of miracleyacchi-lab/open-math-research. The source index records 177 project modules: 169 checked against existing Git blob identities and 8 in this packet. No archive download, code generation or remote executable is needed after that checkout. From this folder:

```sh
sha256sum --strict -c SHA256SUMS
python3 check_receipts.py
python3 restore.py /path/to/base/checkout ./fresh
(cd fresh && sha256sum --strict -c ../Pin/SOURCE_SHA256)
```

The source reconstruction in RESTORE.log used a local mirror with bytes matched against those Git tree identities. RECEIPTS.log checks the original compiler manifests of the Pair modules across the relocated folders. Historical Wide logs are from their own earlier checked packets and are not new replays. For a fresh build use Lean 4.33.1 and compiled mathlib 0df444a360eaa60ab8c11dca51a86af692955474 with its package dependencies only. No previous project objects should be on LEAN_PATH. Build one at a time:

```sh
cd fresh
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
while read -r m; do
  lean -j1 -M3500 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done < ../Pin/ORDER
```

The source/receipt checks are not a fresh transitive rebuild, a full separate replay or the official checker. The historical compiled objects are not distributed.
