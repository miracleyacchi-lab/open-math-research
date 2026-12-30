# Sharper high-occupancy gate: X≥3S/2 is sufficient

30 December 2026 JST. Exact addendum to AOP-Grouped-HighK-Automatic-Partition-ArbitraryMinimum-ExplicitGate.md, with the audited one-hyperplane and double-occupancy sources. Same definitions, arbitrary base m≥3, vector dimensions≥2, S≥5, any chosen last d≥3. Replace its gate X≥2S by the strictly weaker

    X=N/(S+d)≥3S/2,   G=X(d−1)/(S+1)≥S+3+1/d.          (A′)

Then both adjacent true critical secants and all ranks remain expected. No additional min-axis, residue, or partition condition.

## 1. One-occupancy repair when the kernel is at least the single low-cokernel width

In the independently accepted AOP-Unequal-NoWidth-UniversalHyperplane-CokerMotion.md, the actual maximum-rank cokernel bundle argument derives

    u≤a(H−L),    1≤a≤κ,
    u−v=Hκ−Lσ,

under its base independence, penultimate room, evaluation width k≥κ, and actual irreducibility premises; it assumes both true kernel and true dual cokernel dimensions u,v positive by contradiction. The derivation of this inequality itself does not use H≤L; that was invoked only at its conclusion. If H≤L, it still gives contradiction immediately. If H>L and κ≥σ, then

    u−v=Hκ−Lσ ≥κ(H−L)≥a(H−L)≥u,

contradicting v>0. Therefore the original v=1 high occupancy (k+1) repair succeeds also for H>L whenever σ≤S/2, without needing a doubled high group.

When σ>S/2 and H>L, use the original audited double-occupancy proof. It only needs k+v−1≥vS−σ for actual v∈{1,2}. The v=1 proof needs k≥κ=S−σ.

At either critical p, k≥X−1−1/d. Under X≥3S/2, k≥κ for all σ≥1 and S≥5, because 3S/2−1−1/d>S−1. For σ>S/2, we need k+1≥2S−σ. The latter integer is strictly smaller than 3S/2. If S even, 3S/2 integer and k+1≥ceil(3S/2−1/d)=3S/2. If S odd, 3S/2 semi-integer and d≥3, k+1≥ceil(3S/2−1/d)>3S/2. In both cases the needed true evaluation gate holds. The single-high and doubled-high choices use genuine actual mark partitions separately; no common auxiliary marks across different rank proofs are required.

## 2. Automatic partition premise under (A′)

The proof in the parent arithmetic source §2 remains unchanged for α≤X/2−1; all it needs is X≥7.5, positive t,z, and the unchanged G. If d≤4, (A′) already forces X≥2S: at d=4, X≥(S+1)(S+3+1/4)/3; this is ≥2S for S≥5 since S²−(7/4)S+13/4>0. At d=3 the lower bound on X from G is bigger. Thus the old full argument applies for these d.

For d≥5 and α>X/2−1, X≥3S/2≥15/2, so

    β < 2X(S+d)/(X−2) ≤ (30/11)(S+d) < (11/4)(S+d),
    α ≤ sqrt(X(S+d)) ≤ (X+S+d)/2.

Consequently

    α+β < X/2+(13/4)(S+d) ≤ dX−1.

Indeed

    dX−X/2−(13/4)(S+d)
      ≥(3d/2−4)S−13d/4
      ≥ 5/4 >1

for S≥5,d≥5, with the minimal pair S=5,d=5 giving 5/4; the expression increases in either variable in the stated domain. Thus z>β, pure coverage suffices. This proves (P) for every partition, so every actual low-cokernel form is irreducible by the prior partition theorem.

## 3. Remaining gates and conclusion

Actual k+2 base tangent independence follows from the same BC bound and G as in the parent source. Maximal room needs X(d−2)≥2S+2+(S+2)/d. For d≤4 use the old gate just derived and the parent proof. For d≥5, X(d−2)≥9S/2, more than the right side for S≥5. Hence both actual rank charts and all base/room gates hold. Outside the mixed interval use the genuine sign-compatible ordinary slice grouping exactly as before.

Inside q=kS+σ, use single occupancy if H≤L or σ≤S/2, and double occupancy otherwise. The inequality above or the audited double-occupancy H′≤L′ proves maximum transfer rank, with physical last-axis deformation and common actual base rank opens. This proves both exact critical secants, then every rank. No low-width or arbitrary-d conclusion outside the explicit (A′) gate is claimed.
