# Automatic partition irreducibility at the grouped critical arithmetic gate

30 December 2026 JST. Exact theorem, for independent review. This short extension removes every extra partition or minimum-axis condition from the explicit grouped no-width high-occupancy sufficient criterion. It uses the already independently audited AOP-Unequal-NoWidth-DoubleOccupancy-AllRemainders-AllFixedAspectRays.md and AOP-Unequal-DoubleOccupancy-PartitionIrreducibility-MixedScale-AllRanks.md. No low-k or general AOP inference outside the stated numerical gate.

## 1. Theorem

Let the base consist of m≥3 factors of arbitrary vector dimensions a_i≥2. Set N=product a_i and S=sum(a_i−1), with S≥5. Choose any actual last-axis dimension d≥3, and put

    X=N/(S+d),      G=X(d−1)/(S+1).

Assume the two explicit rational inequalities

    X≥2S,         G≥S+3+1/d.                     (A)

Then both true adjacent critical secants of the Segre format (a_1,…,a_m,d) have their expected dimensions, and therefore EVERY secant rank is expected. There is no minimum-axis-size condition, no partition check, no p>B condition, and no congruence or fixed-aspect assumption. The number of factors is arbitrary. The theorem concerns actual algebraic generic ranks; it does not assert Lean verification or research priority.

A particularly clean purely numerical sufficient condition uses d chosen as the largest dimension:

    N≥m(S+5)(S+d),   S≥5,   d≥3.                (B)

Indeed (B) yields X≥m(S+5)≥2S. Since S≤m(d−1), G≥S(S+5)/(S+1)=S+4−4/(S+1)≥S+3+1/d (the last inequality is 4/(S+1)≤1−1/d, true for S≥5,d≥3). Unlike the earlier simple minimum-axis corollary of the partition source, (B) does not require a_min≥m+2.

## 2. Automatic partition premise

At either actual adjacent critical rank p∈{floor(dX),ceil(dX)}, let k=floor(p/d), q=N−p. The exact rounding bounds are

    dX−1≤p≤dX+1,
    X−1−1/d≤k≤X+1/d.

For any nontrivial base partition I|J, order the sides so α=N_I≤β=N_J. Then αβ=N, α≥2, α≤sqrt(N), and S_I=sum_{i∈I}(a_i−1)≤α−1 (expand the product of dimensions). Let S_J=S−S_I and U=S_J+1≤S+1. The premise of the accepted partition irreducibility theorem is

    τ_J(t)+z−t≥β,
    t=max(0,k−α+1), z=max(0,p−α+1),            (P)

where τ_J(t) is the actual generic affine tangent rank on the J-subproduct.

By the primary Blomenhofer–Casarotti arXiv:2312.12335v2, Corollary 3.5 (exact application in the accepted partition source), generic tangent spaces at r owners are independent whenever r≤β/U−U. Thus, for any integer t≥0,

    τ_J(t)≥min(tU, β−U²−U).                    (C)

For completeness set r0=max(0,floor(β/U−U)); independence at r0 (or r0=0) and monotonicity give τ_J(t)≥U min(t,r0), and Ur0≥β−U²−U. This also holds for J one factor: actual tangent is the entire linear ambient at every nonzero mark, so τ_J(t)=β for t≥1 and 0 for t=0. Negative right sides in (C) cause no problem.

We prove (P) by two exhaustive cases.

**Case 1: α≤X/2−1.** Then both t,z are positive (X≥2S≥10), with

    t≥X−α−1/d,
    z≥dX−α,
    z−t=p−k≥X(d−1)−1−1/d.

The gap inequality (A) gives

    X(d−1)≥(S+1)(S+3+1/d),

so z−t≥(S+1)(S+2)≥U²+U. Also

    tU+z−t=tS_J+z
      ≥X(S_J+d)−α(S_J+1)−S_J/d.

Subtract β=X(S+d)/α. The coefficient of X in this difference is

    S_J+d−(S+d)/α
      =[(α−1)(S_J+d)−S_I]/α
      ≥(α−1)(S_J+d−1)/α
      ≥(S_J+1)/2,

where S_I≤α−1, α≥2, and d≥2. Therefore

    tU+z−t−β
      ≥(X/2−α)(S_J+1)−S_J/d
      ≥S_J+1−S_J/d>0.

Both arguments of the minimum in (C), after adding z−t, are now ≥β: namely tU+z−t≥β, and β−U²−U+z−t≥β. Hence (P).

**Case 2: α>X/2−1.** Since X≥10,

    β=N/α <2X(S+d)/(X−2) ≤ (5/2)(S+d).

Also α≤sqrt(N)=sqrt(X(S+d))≤[X+S+d]/2 by AM–GM. Consequently

    α+β < X/2+3(S+d) ≤ dX−1.

For the final weak inequality, using X≥2S,

    dX−X/2−3(S+d)
      ≥(2d−4)S−3d≥1,

since S≥5,d≥3 (at the minimal pair S=5,d=3 the right side is 1, and increases with either parameter). Thus z≥p−α+1≥dX−α>β. Pure coverage already establishes (P), as τ_J(t)≥min(β,t). More directly if t>β, τ_J(t)=β, while z≥t and the conclusion is also immediate; here t≤z by k≤p. Hence every nontrivial partition satisfies the precise (P) criterion for both adjacent critical ranks. It follows from the accepted partition proof that every actual generic low-cokernel form needed by double-occupancy repair is irreducible; no minimum factor size is used.

For clarity about the z≥β argument when τ_J(t)≥min(β,t): true generic t pure points already span min(β,t), and each is contained in its affine tangent. If t≤β then τ+z−t≥z≥β; if t≥β then τ=β and z≥t, so again (P).

## 3. Exact double-occupancy gates and critical conclusion

At either critical p, k≤X+1/d. The BC far-subgeneric base bound gives actual k+2 tangent independence because

    N/(S+1)−X = G≥S+3+1/d,

hence k+2≤X+2+1/d≤N/(S+1)−(S+1).

The maximal high-group room required for v∈{1,2} is (k+2)S≤N−(2k+2). Equivalently k(S+2)+2S+2≤N; by k≤X+1/d it suffices

    X(d−2)≥2S+2+(S+2)/d.                      (R)

If d≥4, the left side is ≥4S, more than the right side for S≥5. If d=3, (A) gives X≥(S+1)(S+3+1/3)/2, strictly greater than 2S+2+(S+2)/3 for every S≥5: multiply by 6 and compare 3(S+1)S+10(S+1) with 14S+16, leaving 3S²−S−6>0. Thus (R) is proved.

If q≤kS, the actual k-owner base tangent spans plus the other p−k generic radial marks fill the quotient, in every last-axis basis slice. If q≥(k+1)S, the actual k or k+1 owner tangents and the other true radial marks give independent reduced tangent sums in each slice. These sign-compatible cases use the base tangent independence above, genuine generic radial span extension, and common finite rank opens. Therefore ordinary last-axis grouping is enough.

Otherwise q=kS+σ with 1≤σ<S. From k≥X−1−1/d≥2S−1−1/d and integer k, k≥2S−1. This implies the component evaluation dimension gate k+v−1≥vS−σ for both v=1,2. All actual base tangent and room gates are as checked above. Group the exact H=p−kd extra owners in pairs (one singleton if odd) as in the accepted double-occupancy proof. The number H′ of high groups is ceil(H/2)≤L′=d−H′, regardless of the original remainder; H=0 is already direct grouping. All actual low-cokernel forms are irreducible by §2. The accepted no-width actual cokernel bundle motion achieves expected rank for either signed room. It preserves actual nonzero base and last vectors and is not an arbitrary abstract block substitution.

The adjacent floor and ceiling have therefore both been proved in exactly the actual dimensions; at a perfect rank where these coincide the same argument applies once. Any smaller rank inherits affine tangent independence by taking a subset of a true independent tuple. Any larger rank inherits full affine tangent span by appending actual nonzero pure points to a full-span tuple. This proves the theorem including all ranks.

No claim is made for d=2 by this proof (maximal v=2 room may fail; all-binary known separate results can be used if appropriate), for shapes failing (A) or (B), or for arbitrary small-k extreme-skew formats. The partition premise alone also does not replace the other actual base or motion gates. All genericity assertions are inherited from the independently audited actual grouped and partition proofs, which use physical pure marks and common rank opens on the appropriate irreducible products.
