# Corrected relative worklist using previous density gates

This adds no new rank proof. It intersects the hash-pinned roster
m54residual with the already accepted Wave43 and Wave45 cylinder
theorems and computes exact overlap. Omitted other known gates can
only shrink the list further. No new key count should be credited
to these *already published* geometric results.

- In the previous 14,629-key / 81,582-format roster, Wave45's
  WideFleetFree41 charged_grid covers 19 full keys / 55 formats.
- The separate earlier WideFleet40 first and fleet close 181 further
  full keys / 648 formats and 124 formats in 44 partial intervals.
  The chosen lower-width branches are disjoint; there is no overlap
  with the Wave45 keys in this bounded roster.
- Result against these explicit predicates: **14,429 keys still lack
  their top witness, 80,755 strict formats absent from these gates**.
  The 44 partial intervals still retain a key with only a shorter
  uncovered suffix. These are not global unresolved counts.

For each applicable j and l=7 or 26, set δ=E-jL≥2, h=floor(L/δ).
If h≥l, this choice is optimal for the two simultaneous conditions
c≤floor(c/l)h and c≤(R-jc)h of the checked theorem, since both right
hand sides increase in h in the allowed domain. For a fixed c
interval [lo,hi], cap=floor(Rh/(1+jh)), v=min(hi,cap), and
last=min(v,floor(v/l)h) is the maximal admissible integer c. Indeed
v constrains the owner budget, and inside its l-block the second
constraint is one upper bound; last is in that block because h≥l.
If last≥lo, its actual grid projects to every smaller point in the
same critical rank plateau. Exact theorem hypotheses at last are
rechecked independently when the record is emitted.

Use the earlier pinned m54residual and the two original frozen
compilation directories (Wave45 compiled42-fee and Wave43
compiled41-fleet) on disk:

    sha256sum -c --quiet SHA256SUMS
    python3 -B overlay.py /path/to/m54residual /path/to/compiled42-fee \
      /path/to/compiled41-fleet > /new/overlay.json
    cmp overlay.json /new/overlay.json

The exact synthetic fee comparison and prefix arithmetic are C
bookkeeping. The archived device does not repeat the Lean checks.
