# Reproduce
Python 3, NumPy for local/literal ranks. Run in this directory:
```sh
python explore.py
python packing.py
python variable.py
python family.py
python local.py
python literal.py
sha256sum -c SHA256SUMS
```
explore.py: finite oriented shapes A even 6..32, B=4..70, L<C<min((A-1)(B-1),300). Three deterministic candidate binary words (some duplicates removed), all windows subject to gates, not exhaustive over all circular words. G38C comparison uses the alternating-majority word and its original r-C gate. The counts are not global novelty claims.
packing.py: for small s=3..7, B<=60, C<min((A-1)(B-1),250), with an additional C<=3B+2A filter, tests pure partial graph allocations (disjoint donor subsets; no full recipients). Searches the original G38C failures. 61 examples, 59 outside the selected uniform windows.
variable.py: bounded forward-variable window attempt, selected small shapes; no additional example over the checked pure/ uniform gates. Negative control, not an obstruction to arithmetic graph existence.
family.py: 45 sampled formula/graph gates, not the general proof. The proof is in PROOF.md §§2–3.
local.py: actual GF(1009) quotient maps from own radial products, exact full-column rank/elimination and projected partial rank. 2,450 parameter samples, with 31 discarded nongeneric specializations and deterministic retry documented (not an assertion every finite-field draw works).
literal.py: exact total tangent rank for 8 literal formats with integer factor arrays in literal.json. One format has a=4 for local comparison; it was previously closed.
All results on arbitrary integers come from the paper argument; no Lean or independent external validation.
