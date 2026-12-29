# Signed braided satellite theorem with bounded-aspect applications

30 December 2026 JST. Paper mathematics, secondary audit requested, no Lean, no finite seed. Let a≤b<c be positive integer vector dimensions in strict balanced H3, put L=a+b−2, t=c−L, r=floor(abc/(L+c)), E=ab−r. The true affine r-tangent rank is r(L+c) in each of these two explicit general regions:
- b≥4000, a−3≥(12/5)√b, 38√b≤t≤L−5√b;
- a≥4000, a≤b≤400a, 32√b≤t≤b.

The first region in particular includes every eligible bounded aspect a≤b≤400a at a≥4000 with t in its displayed interval. When t can exceed b it uses the geometric source theorem itself, not the old §3 uniform corollary restricted to t≤b. The source is [BRAID §§1–3](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/BRAID.md), blob ed1bce5f5f0b099f5a553ca93d3fc7b2a593c4fb.

## 1. Reverse only the true final capacity sign

Use exact source notation M_i,K_g,d_i,ell_g,N_g and balanced integers σ_g≤0 summing to σ=r(L+c)−abc≤0; put Z_g=K_g ell_g−N_g+σ_g. In the frozen BRAID source, keep the derivative slope parameters, whole-label counts, near/far satellite lists, grouped contacts, parity token, ordinary rows, receiver slot overlaid capacities, saturation on the original normalized CUBEROOT rank, and common raw-rank opens. Their exact formulas only depend on the actual integer counts and assignments y_i−y_(i−1)=M_i d_i−Z_(i+2). In particular the geometric construction still demands min M_i≥K_+, 1≤d=min d_i≤D=max d_i, all group and p_i bounds, and its original receiver capacity test
  ell_g^°>0,  K_g ell_g^°+σ_g ≥ p_i(d_i+1).                          (1)
This is a stronger literal actual foreground condition when σ_g≤0, and we verify it below rather than assume a ceiling certificate at the wrong rank.

Under (1), the source independent satellite slots and the CUBEROOT core have **no** loss: the latter's rank after projection away from the entire allocated disjoint slots is min(p_i(d_i+1), K_g ell_g^°)=p_i(d_i+1). Append the other donors' actual ordinary vectors, genuinely free for this receiver's test as proved in BRAID §2. Before adding, the satellite ordinary vectors were included in the source slot counts (one each, not omitted); the core also contains its own ordinary vectors. The true total count with all appended ordinary labels is N_g+M_i d_i−y_i+y_(i−1)=K_g ell_g+σ_g≤K_g ell_g. Since pure products span the receiver ambient, their generic sequential choices remain independent modulo the already attained row span until this **entire** row count is reached. Thus the original common-open argument establishes independence simultaneously at every receiver, not fullness. Reverse the literal full-pivot and partial limits with the same marked point family; their normalized lists retain all original tangent parameters as in FIRST_GAP. Therefore this gives expected true affine independence at r. The only replacement in the terminal argument is retention of every actual row under signed target capacity, rather than saturating each target and allowing up to σ_g rows to be lost.

## 2. Uniform bound, retaining the exact σ_g identity

Write r=am+h, 0≤h<a, choose balanced bits u_i=M_i−m and let d_0=2m−b. Then d_0=D*−e with
  D*=bt/(2L+t),  0≤e<2.
This uses m=floor(bc/(L+c)) exactly (double flooring). We have d_i=d_0+u_i+u_(i+1), so D−d≤1 by cyclic balance, d≤d_0+1 and D≤d_0+2. Also K_+≤b/2 once d_0≥0, K_-≥b/3−1 and M_+≤2b/3+1 if t≤L. The exact prefix C_i−C_(i−1)=M_i d_i−Z_(i+2) has range at most 2b+t+6a by the balanced-bit expansion in [MIX §1](https://github.com/miracleyacchi-lab/open-math-research/blob/460ee1606f18e241b197b20950df43c90e6314b1/Friedland/Workstreams/RECT-H3/2026-12-16/half-billion-and-middle-strips/MIXED_FIRST_INTERIOR.md), blob 383f2ca0ce7845b167588acd3becd05e52bb16ff; this bound needs only the balanced positive M and discrepancy <1 from σ_g−σ/a, not σ_g≥0 and not the original numerical MIX width range. It is the same signed prefix identity used in AOP-Arbitrary-MinAxis-Long-Third-Signed-Floor-CLEAN-20261230.md. In the first displayed region the range ≤10b (t≤L≤2b); in the second it is ≤9b.

Choose one genuine grouped satellite packet of size w=W=ceil(√(D+1))+1. Then w(w−1)≥D+1. Provided w≤min(d+1,K_-−D−1), use
  y_i=C_i−min C+W D,
  q_i=floor(y_i/d_i),     T=W+floor((W+10b)/d),
  V=ceil((M_++T−2W)/K_-).
As 0≤D−d≤1 we have W≤q_i≤T and v_g≤V, with v_g the exact source count of occupied ordinary slots. Define parity u_i'=(d_i−r_i) mod 2 and p_i=M_i−q_i−1−u_i', where r_i is the divided remainder and the prime distinguishes this parity bit from the M_i bit above. The source receiver computation, directly from the exact delivery identity, is
  K ell_g^°−p_i(d_i+1)+σ_g
   =N_g−M_i+q_i+1+s_i+u_i'(d_i+1−K)
    −q_j(K−d_j)+r_j−K(1+u_j'+v_g),                                   (2)
where s_i=d_i−r_i≥1, i=g−2,j=g−3. Thus exactly as in the source it is sufficient that
  m−T−2≥K_++3,
  (a−3)m+W+2≥(T+1)(K_+−d)+K_+(2+V).                                (3)
Indeed N_g−M_i≥(a−3)m and the listed bounds give this inequality term by term. Unlike the ceiling corollary, no upper bound on positive σ_g is needed to infer ell_g^°>0: (2) and σ_g≤0 imply K ell_g^°≥p_i(d_i+1)>0.

## 3. Exact ample range sufficient for the true packet

In the first region t≤L≤2b implies D*≥t/6, hence d>D*−2≥(38/6)√b−2≥6√b at b≥4000. In the second t≤b implies D*≥t/5, and d>(32/5)√b−2≥6√b. In either case D*≤b/3 and D≤b/3+2. Consequently
  w≤√(b/3+3)+2≤(31/50)√b,
and w≤d+1. The last numerical inequality follows by dividing by √b and using b≥4000 (the resulting upper bound decreases in b). The crucial paired-slot size limit follows from
  K_-−D−1 ≥ (b−3D*)/2−4 = b(L−t)/(2L+t)−4.
In the first region the right-hand side is at least (5/6)√b−4≥(31/50)√b. In the second it is at least (a−2)/5−4≥(31/50)√b by b≤400a and a≥4000: at a=4000 compare (a−2)/5−4 with (62/5)√a, and the positive gap is increasing thereafter.

The exact counts now give T≤.62√b+(.62√b+10b)/(6√b)≤2.30√b, and V≤3 since M_+≤2b/3+1, K_-≥b/3−1, and b≥4000 imply (M_++T)/K_-<3. The first test in (3) follows from m−K_+=d_0≥d−1≥6√b−1. For the second, its right-hand side is at most K_+(T+6)≤(b/2)(12/5)√b (using 6≤.10√b), while its left is at least (a−3)b/2. In the first region the bound on a is explicit. In the second it follows from b≤400a and a≥4000, as a−3≥48√a≥(12/5)√b. All integer row conditions (1)–(3), including d_i+1≤K for the normalized core, are thereby verified symbolically. This concludes both claimed families.

Neither region covers the seam t≥L−5√b unless it separately belongs to the second range; at or above t=L the original satellite slots can really fail their paired K−D room, so no continuation is inferred. The related CENTERED geometric paired-packet test is plausibly reusable at signed exact target deliveries, but its archived masks are for ceiling budgets and are not consumed here. No change is made to the existing H3 repository or its paused Leanization.
