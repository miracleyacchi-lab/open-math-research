# Signed braided satellite theorem with bounded-aspect applications

30 December 2026 JST. Paper mathematics, secondary audit requested, no Lean, no finite seed. This V2 tightens only the signed cyclic discrepancy and starting t thresholds, preserves the original proof note, and makes the restored-pivot row count explicit. Let a≤b<c be positive integer vector dimensions in strict balanced H3, put L=a+b−2, t=c−L, r=floor(abc/(L+c)), E=ab−r. The true affine r-tangent rank is r(L+c) in each of these two explicit general regions:
- b≥4000, a−3≥(12/5)√b, 20√b≤t≤L−5√b;
- a≥4000, a≤b≤400a, 16√b≤t≤b.

The first region in particular includes every eligible bounded aspect a≤b≤400a at a≥4000 with t in its displayed interval. When t can exceed b it uses the geometric source theorem itself, not the old §3 uniform corollary restricted to t≤b. The source is [BRAID §§1–3](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/BRAID.md), blob ed1bce5f5f0b099f5a553ca93d3fc7b2a593c4fb.

## 1. Reverse only the true final capacity sign

Use exact source notation M_i,K_g,d_i,ell_g,N_g and balanced integers σ_g≤0 summing to σ=r(L+c)−abc≤0; put Z_g=K_g ell_g−N_g+σ_g. In the frozen BRAID source, keep the derivative slope parameters, whole-label counts, near/far satellite lists, grouped contacts, parity token, ordinary rows, receiver slot overlaid capacities, saturation on the original normalized CUBEROOT rank, and common raw-rank opens. Their exact formulas only depend on the actual integer counts and assignments y_i−y_(i−1)=M_i d_i−Z_(i+2). In particular the geometric construction still demands min M_i≥K_+, 1≤d=min d_i≤D=max d_i, all group and p_i bounds, and its original receiver capacity test
  ell_g^°>0,  K_g ell_g^°+σ_g ≥ p_i(d_i+1).                          (1)
This is a stronger literal actual foreground condition when σ_g≤0, and we verify it below rather than assume a ceiling certificate at the wrong rank.

Under (1), the source independent satellite slots and the CUBEROOT core have **no** loss: the latter's rank after projection away from the entire allocated disjoint slots is min(p_i(d_i+1), K_g ell_g^°)=p_i(d_i+1). Append the other donors' actual ordinary vectors, genuinely free for this receiver's test as proved in BRAID §2. Before adding, the satellite ordinary vectors were included in the source slot counts (one each, not omitted); the core also contains its own ordinary vectors. The true total count with all appended ordinary labels is N_g+M_i d_i−y_i+y_(i−1)=K_g ell_g+σ_g≤K_g ell_g. Since pure products span the receiver ambient, their generic sequential choices remain independent modulo the already attained row span until this **entire** row count is reached. Thus the original common-open argument establishes independence simultaneously at every receiver, not fullness. Reverse the literal full-pivot and partial limits with the same marked point family; their normalized lists retain all original tangent parameters as in FIRST_GAP. For clarity, the radial C-arms have rank rc, and the two own/incoming full slots in receiver g have K_g(M_g+M_(g−1)) rows. The normalized independent residuals contain Σ N_g exterior ordinary rows and Σ M_i d_i kernel derivative rows. Restoring those exact pivots gives rL additional rows: use Σ N_g=(a−2)r, d_i=M_i−K_(i+1), and telescoping cancellation of Σ K_g M_(g−1). The original upper row bound is therefore attained. The only replacement in the terminal argument is retention of every actual row under signed target capacity, rather than saturating each target and allowing up to σ_g rows to be lost.

## 2. Uniform bound, retaining the exact σ_g identity

Write r=am+h, 0≤h<a, choose balanced bits u_i=M_i−m and let d_0=2m−b. Then d_0=D*−e with
  D*=bt/(2L+t),  0≤e<2.
This uses m=floor(bc/(L+c)) exactly (double flooring). We have d_i=d_0+u_i+u_(i+1), so D−d≤1 by cyclic balance, d≤d_0+1 and D≤d_0+2. Also K_+≤b/2 once d_0≥0, K_-≥b/3−1 and M_+≤2b/3+1 if t≤L. The exact prefix C_i−C_(i−1)=M_i d_i−Z_(i+2) has range at most 2b+a+t, using the dimension-free primitive in [HALL_WINDOW §2](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/HALL_WINDOW.md), blob 85266ee9a69ec93f98014adc53de789fe09d2d6a. Precisely, with ω_i=−frac((i+1)r/a), one may take
  C_i=(m+d_0)ω_i+(2m−d_0−1)ω_(i+1)+(m+t−2d_0+a−3)ω_(i+2)
      −u_(i+1)−u_(i+2)−u_(i+1)u_(i+2)+frac((i+3)σ/a).
Taking the cyclic difference uses ω_i−ω_(i−1)=u_i−h/a, u_i²=u_i and
frac((i+3)σ/a)−frac((i+2)σ/a)=σ/a−σ_(i+2), which holds for negative σ as well. The three coefficients are nonnegative since d_0≥0, 2m−d_0−1=b−1 and 2d_0≤t; they sum to 2b+a+t−4. The bit and fractional term together have oscillation at most 4. Thus the claimed bound holds regardless of sign and of the original b≥4a numerical case. Here it is at most 5b in both displayed ranges (t≤L≤2b).

Choose one genuine grouped satellite packet of size w=W=ceil(√(D+1))+1. Then w(w−1)≥D+1. Provided w≤min(d+1,K_-−D−1), use
  y_i=C_i−min C+W D,
  q_i=floor(y_i/d_i),     T=W+floor((W+5b)/d),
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

In the first region t≤L≤2b implies D*≥t/6, hence d>D*−2≥(20/6)√b−2≥3√b at b≥4000. In the second t≤b implies D*≥t/5, and d>(16/5)√b−2≥3√b. In either case D*≤b/3 and D≤b/3+2. Also ell_g=a−2+t−d_(g−1)>0 because d_(g−1)≤D*+2≤t/2+2. Consequently
  w≤√(b/3+3)+2≤(31/50)√b,
and w≤d+1. The last numerical inequality follows by dividing by √b and using b≥4000 (the resulting upper bound decreases in b). The crucial paired-slot size limit follows from
  K_-−D−1 ≥ (b−3D*)/2−4 = b(L−t)/(2L+t)−4.
In the first region the right-hand side is at least (5/6)√b−4≥(31/50)√b. In the second it is at least (a−2)/5−4≥(31/50)√b by b≤400a and a≥4000: at a=4000 compare (a−2)/5−4 with (62/5)√a, and the positive gap is increasing thereafter.

The exact counts now give T≤.62√b+(.62√b+5b)/(3√b)≤2.30√b, and V≤3 since M_+≤2b/3+1, K_-≥b/3−1, and b≥4000 imply (M_++T)/K_-<3. The first test in (3) follows from m−K_+=d_0≥d−1≥3√b−1. For the second, its right-hand side is at most K_+(T+6)≤(b/2)(12/5)√b (using 6≤.10√b), while its left is at least (a−3)b/2. In the first region the bound on a is explicit. In the second it follows from b≤400a and a≥4000, as a−3≥48√a≥(12/5)√b. All integer row conditions (1)–(3), including d_i+1≤K for the normalized core, are thereby verified symbolically. This concludes both claimed families.

Neither region covers the seam t≥L−5√b unless it separately belongs to the second range; at or above t=L the original satellite slots can really fail their paired K−D room, so no continuation is inferred. The related CENTERED geometric paired-packet test is plausibly reusable at signed exact target deliveries, but its archived masks are for ceiling budgets and are not consumed here. No change is made to the existing H3 repository or its paused Leanization.
