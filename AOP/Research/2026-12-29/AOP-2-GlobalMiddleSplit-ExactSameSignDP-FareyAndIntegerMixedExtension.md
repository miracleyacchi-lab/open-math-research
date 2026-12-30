# Global middle splitting: exact same-sign arithmetic, Farey gap, and mixed integer extension

30 December 2026 JST. PAPER theorem, no Lean. Uses the universal mixed local theorem for a × k × C, k≥2, k≤p≤M=min(a,C), with p genuine own tangents and q additional simple AC radials times all of middle space, proved in the prior symbolic cross and core notes. The following is a sufficient GLOBAL AOP rank gate for arbitrary a,b,C,r. It does not assert closure of mixed-sign partitions.

## 1. Actual gluing, precise local signs

Let A= aC-r, L=a+C-2, θ=A/L (assume a,C≥2, r≤aC). Split the middle factor B=⊕_j B_j, dim B_j=k_j, and put p_j genuine own points in block B_j, with all remaining r−p_j points inducing simple outside AC radial spaces tensored with B_j. Thus sum k_j=b, sum p_j=r. The global tangent space of these actual marks is the direct sum of precisely these mixed local tangent spaces: an own tangent varies A and C only in its own B_j, while its B-arm varies every B_j independently. Therefore the signed parameter-count conormal room in block j is exactly

    Ψ_j = k_j aC - p_j(a+C+k_j-2) - k_j(r-p_j)
         = k_j A - p_j L.

The sum is Δ=bA-rL=a b C-r(a+b+C-2). If every local mixed conormal equals max(0,Ψ_j), and all Ψ_j have a common weak sign, the actual global conormal is max(0,Δ). Local generic rank opens are simultaneously achievable: for a fixed j, all p_j own A,C factors, own B_j factors, and r-p_j foreign A,C factors are physically freely choosable at that block, so the local witness is a nonempty open in the COMMON irreducible parameter space of all marks with prescribed B-support. The finite intersection is nonempty. This argument handles moving q without assuming independent local radial lists across blocks.

## 2. Additional exact local integer densities, with outside radial fibers

For a middle block of arbitrary width k≥2, let p=nk, integer n≥1 with 2n≤M, and q≥0 additional exterior AC radial factors. The prior integer-density cyclic conormal proof (AOP-2-ArbitraryA-IntegerRadialDensity-ActualConormalCyclicCrossRepair.md) applies with the following exact modifications. In each coordinate l, n own x,z marks span U_l,V_l. The baseline conormal quotient (A_space/U_l)⊗(C_space/V_l) annihilates p−n+q true foreign projected simple radials. Its dimension is

    max(0,D0), D0=(a−n)(C−n)−(p−n+q).

For an ordered pair distinct slots l,j, the n×n true projected Cartesian grid of slot j is independent because 2n≤M. The remaining p−2n+q projected radials can span a generic maximal pure-generated subspace modulo the grid, by independent original factors, even with exterior q labels. Thus the n(n−1) crossed evaluations have rank min(max(0,D0),n(n−1)). Perturb the true middle factors by e_j+ε c_(j,i)e_(σ(j)), with derangement σ and distinct scalar c within each slot. The exact difference of the two actual A/C-arm equations at owners (j,i),(j,i') divided by ε forces that crossed entry in target σ(j); exterior radial constraints are unaffected. The augmented system is regular at ε=0, where the conormal has dimension

    k max(0,D0−n(n−1))
      = max(0,k aC - p(a+C+k−2)-kq).

Its nonzero rank minor persists at finite ε, and the appended constraints are redundant in the actual tangent span. The equality is then by parameter count. All actual rank opens, including external projected radial ranks modulo the grid, coexist in the original parameter product. This proves local integer density for ALL k≥2 and p=nk, without the upper bound p≤M.

The n=1 case needs no cross repair and also holds for k=1.

## 3. Exact low-density and one-dimensional blocks; no hidden k=1 shortcut

For 0≤p≤k, choose p true independent middle coordinate owners. Each used middle row has quotient dimension (a−1)(C−1), annihilating p−1+q projected radial factors; each unused row has ambient dimension aC and annihilates p+q generic radials. Thus exact generic conormal is

    p max(0,A−L) + (k−p) max(0,A),    A=aC−(p+q).

In particular, if A≥L, this equals Ψ=kA−pL, and is row-expected; if p=k, it equals max(0,Ψ) for every A≥0. If 0<A<L and 0<p<k, the formula has mixed internal signs and is strictly greater than max(0,Ψ). This is exact for generic independent-middle factors; no other choice increases generic tangent rank because independent middle labels are open dense.

For k=1 and p≤M, a and C factors of p own marks are each independent generically. Their true tangent sum is the matrix tangent with annihilator (a−p)×(C−p), while q generic outside simple radials project freely there. The exact conormal is

    max(0,(a−p)(C−p)−q)=max(0,A−pL+p(p−1)).

Hence for p>1 a width-one block is NOT row-expected except vacuous negative expected sign. A column-sign block is permitted exactly when that true matrix expression vanishes. p=0,1 behave as in the previous formula. p>M gives zero matrix conormal since one factor's own spans all of its space; it cannot contribute a row-sign block except if Δ=0 and Ψ=0.

## 4. Fully exact same-sign DP for the available local witnesses

For each sign s∈{row,col}, define finite sets T_s(k) of integers 0≤p≤r for 1≤k≤b. Require respectively Ψ=kA−pL≥0 or ≤0. Include p only if one of the following proved local witnesses applies:

* k≥2, k≤p≤M, universal symbolic mixed theorem;
* k≥2, p=nk with integer 1≤n and 2n≤M, §2;
* 0≤p≤k, low-density exact formula in §3 equals max(0,Ψ);
* k=1, literal matrix formula equals max(0,Ψ), or p>M and Ψ≤0.

(The union can include further prior verified local theorems, but no such theorem is implicit.) Let Reach_s(0)={0}; for 1≤w≤b set

    Reach_s(w)=⋃_{1≤k≤w}{p+v : p∈T_s(k), v∈Reach_s(w−k), p+v≤r}.

Then r∈Reach_s(b) is NECESSARY AND SUFFICIENT for a partition using precisely these allowed local witnesses of sign s. Induction removes/adds the final block; a witness pointer recovers actual widths and own counts. By §1 every successful dispatch proves the actual global expected rank. This is finite arithmetic only; failure does not prove a defect or impossibility of another construction. Use row sign when Δ≥0 and col sign when Δ≤0, either when zero.

## 5. Simpler central arithmetic and exact reduced-rational family

Suppose A≥L and r≥b. Ignoring the optional §2 integer-only blocks and width-one matrix saturation, standard row-sign blocks of size 2≤k≤M admit EVERY p in [k,min(M,floor(kθ))], and width1 admits p=1. Thus Pmax(0)=0,

    Pmax(w)=max(Pmax(w−1)+1,
               max_{2≤k≤min(w,M)}[Pmax(w−k)+min(M,floor(kθ))]).

Every total r in [b,Pmax(b)] occurs: take one maximizing width partition, then its contiguous own intervals can reduce its total by any integer down to sum widths b. For the standard column regime θ≥1 with r≥b and k≥2, allowed widths 2≤k≤floor(M/θ), own interval [ceil(kθ),M]. For a fixed number of blocks N, minimum own sum with width total b is the DP Pmin(N,b) via costs ceil(kθ), and every total between Pmin(N,b) and NM is possible by increasing within the minimizing partition. Width-one true matrix options, if desired, are included by §4. These are exact arithmetic tests for their expressly stated witness families.

In particular, let r/b=p/k in lowest terms with 2≤k≤p≤M. Then k|b, and splitting into b/k copies of width k each with p own marks gives the exact actual expected rank at this r, for EITHER sign Δ, with no condition on θ (uniform local Ψ signs). The integer density analogue r=nb, 1≤n≤M/2, follows from §2 or the previous global integer proof. These are new unconditional rank families, not an all-rank classification of each format. If r≤b and A≥L, independent middle coordinates give expected row rank directly by §3.

The Farey-type obstruction is exact for the standard witness family: if Δ≥0, any average r/b of allowed local slopes p_j/k_j must be at most the largest allowed slope ≤θ; analogously for Δ≤0 it must be at least the smallest allowed slope ≥θ. Therefore if the interval [r/b,θ] in row sign (or [θ,r/b] in column sign) contains no eligible slope, no such partition works. Integral-density witness slopes from §2 add only integers. The numerator≤M cap is essential; for fixed min-axis and increasingly large b the two consecutive critical ranks usually cannot BOTH be uniform reduced-rational dispatches: their reduced denominators k0,k1 have lcm b (since gcd(r,b) and gcd(r+1,b) coprime), so if each k_i≤M, then b≤M². This is an arithmetic METHOD obstruction only, not a secant defect.

A simple row sufficient greedy bound follows from an eligible standard slope p/k≤θ. Put floor(b/k) width-k blocks, the residual t=b mod k width-one blocks. Their total own capacity is floor(b/k)p+t. Hence any r≥b satisfying

    b(p/k)−r ≥ t(p/k−1)

is covered by this partition. For increasingly large b in a fixed strict slope interval this gives actual coverage by a rational interior slope whenever available; at critical ranks that interval is typically O(1/b), so no uniform solution follows.

## 6. Remaining obligation

Critical r not passing same-sign DP requires a larger exact mixed local theorem (allowing p>M and genuinely fractional p/k), or actual cross-block transfer from overfull local tangent surplus into positive conormal of other blocks. Simply merging two mixed blocks is valid when combined p≤M (then the universal local theorem applies to the merged block); no general merger above M is proved here. The local proof at integer density does not repair arbitrary unequal-density mixed signs. No global AOP claim, no H3 Lean action.
