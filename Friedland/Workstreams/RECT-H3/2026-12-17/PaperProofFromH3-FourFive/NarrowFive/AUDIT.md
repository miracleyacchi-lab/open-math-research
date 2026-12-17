# Strict five-row official remainder at b≤40

Frozen source 460ee1606f18e241b197b20950df43c90e6314b1,
2026-12-16/core-seam-and-repeated-eigenslot/PROOF item 4, baseline_sieve.py,
windows.py/log and block.py. The wording of 72f08c7b five-rows-and-third-width/
PROOF item 1, “for b≤40 and E≤2b”, omits the case b≤40 and E>2b.
This is a missing reference, not an uncovered geometry: item 4 of
460ee160 explicitly covers all a=5,b≤40 including that case. The other
source, SMALL_SEAM, is not by itself a theorem above E=2b.

## Exact backward selector
Let L=b+3; target a=5, b≤40, c≥L+5=b+8 and E>2b (strict upper endpoint).
Use E=floor(5bL/(L+c)); equivalently the target interval is
b+8≤c≤min(4(b−1)−1, floor(5bL/(2b+1))−L).
Direct enumeration gives 2,250 strict formats before the split,
252 in the already earlier c≤L+4 branch and 1,743 with c≥L+5,E≤2b.
There remain 255. For these, the frozen catalogue's union coincides
exactly with the following simpler ordered decision list (some frozen
gates overlap, but no further format is needed):
1. E−L≤9: normal, one format (5,11,19).
2. E≤jL for the largest j with j(L−j+1)≤E: canonical, 72 formats.
3. 5 divides R: divisible-owners construction, 34 formats.
4. Otherwise, 148 records from windows.log.

These statements are checked by direct enumeration and equality of
keys with the frozen catalogue. In the active box, the first three
decisions depend only on (b,R), never on the chosen c of fixed R.
Therefore the 148 records need only 126 actual rank witnesses, one
at the largest c in each active fixed-(b,R) group. The remaining 22
dimensions follow by a surjective third-factor projection of a
full literal tangent sum, preserving R exactly. The whole active
box has 218 groups. A bounded witness at the old endpoint need not
have the bound required at the smaller c; reinterpolate there.
No assumption on monotonicity of a Gale scalar inequality is made.

As an official-scope cleanup: drop a=6, inclusive upper equality
and the c≤L+4 entries from this route. The 1,743 E≤2b dimensions
are not thereby globally discharged: keep them in a distinct
SMALL_SEAM leaf, which can itself inherit the original small window
as its initial widths. Do not infer that all other windows.log keys
are removable from that separate proof. The later 41≤b<2600 FIVE
proof and its 29 endpoint witnesses are unrelated to these 126.

## Why each reduced matrix certifies the literal tangent map
For a frozen seed, take the actual pair marks x_i,y_i, use the
first c standard basis vectors as third marks z_1,…,z_c, and
then take the generated rows of ZZ as the remaining z_j.
With radial products independent as checked, let W be the
annihilator of their span in (A⊗B)^*. A three-factor tangent
annihilator is exactly a linear T:C→W satisfying
  M_i T(z_i)=0 for every i,
where M_i consists of the evaluations at the actual first and
second tangent arms with the other factor fixed. This equivalence
follows by three-arm expansion: third velocities put every value
in W, first and second velocities impose precisely the displayed
conditions. This is not a Gale support-rank bound. Choose K_i
as the nullspace basis of M_i for i≤c. Since z_i=e_i, there is
one independently parameterized value T(e_i)=K_i u_i; no
relation on these values is omitted yet. For j>c the remaining
equations are exactly
  ∑_i ZZ[j−c,i] M_j K_i u_i=0.
The assembled block G is that matrix. Full column rank proves
T=0, not merely zero intersection of a sampled auxiliary
subspace. Hence the actual tensor tangent over F_1009 has full
rank. The same integer x,y,z vectors in the **original** matrix
give a nonzero integer minor, because an actual characteristic-p
minor is nonzero. No equality of nullspace dimensions after
base change is assumed. The fixed minor in the format of
interest has degree ≤2abc, so coordinate interpolation chooses
bounded marks once for all complex targets.

Exact replay regenerates only the selected endpoint certificates
using the unchanged frozen cert() and stored seeds. Blocked
elimination in block.py is over F_1009, with binary64 only
holding exact integers; a trailing update sums at most a panel
of products of residues before reduction, so no numerical rank
threshold is relevant. This paper audit does not claim Lean,
submission or a reproof of the earlier normal/canonical/divisible
geometric lemmas.
