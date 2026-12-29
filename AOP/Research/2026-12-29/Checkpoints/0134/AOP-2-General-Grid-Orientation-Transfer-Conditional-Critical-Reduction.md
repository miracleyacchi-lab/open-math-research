# Exact mixed orientation redirection for regular-grid donor: finite-shape critical correction gate

30 December 2026 JST. New genuine two-parameter transfer theorem, pending independent audit. It upgrades the earlier uniform regular-grid donor reduction to the entire critical overshoot WHEN an explicit small mixed matrix has full rank. Nine distinct rational-aspect shapes already pass the exact gate. This is a theorem uniform over every scaled width given a shape and actual receiver seed, NOT a symbolic proof that the mixed matrix always has full rank, NOT a proof that every seed exists. No full AOP claim.

## 1. Setup and exact actual relation space

Use notation of AOP-2-General-Regular-Grid-Donor-Reduction-Overshoot.md: k≥l,u=k+l,U=l u,V=k u,n0=kl,a l/u integral,a≤u², R=a k/u,C=a l/u, donor occupied simple grid row degree R,col degree C,r0=a n0. Generic donor A vectors x_i, original y_i=e_{p_i},z_i=e_{q_i}. Receiver aggregate L scaling blocks with actual full at r0 L−K and K fictitious fillers, augmented cross full. Assume
    Ccap=R(C−1)≤K≤Bcap=C(R−1).
At baseline true grid donor, choose a literal diagonal right-inverse basis of tangent columns: at every EMPTY cell (p,q), the R A vectors from its row give C-arm columns directed e_q, and C A vectors from its col give B-arm columns directed e_p; these a columns basis of A at that cell. At every OCCUPIED cell choose a A-arm coordinate columns at its unique old mark. This is exactly aUV independent actual tangent vectors, witness from generic full grid geometry. These fixed columns remain a diagonal basis under sufficiently small internal factor perturbation.

The donor has true ordered row-overlap relation u,v same p: A-arm at u direction x_v minus C-arm at v direction z_u. Ordered col-overlap relation u,v same q: A-arm at u x_v minus B-arm at v y_u. At baseline both zero; their counts are V Bcap and U Ccap respectively, total r0(a−2). Only their true vectors used, no reliance on relation-space basis assertion for final rank. External B,C tilts into receiver w_i^B,w_i^C give row-relations B leakage and col-relations C leakage by exact normalized differences proved previously.

For each donor C coordinate q, let M_B(q) be K×Bcap matrix of projected base row-relations in receiver cross quotient dimension K. Its columns from ordered u∈col q, v∈row u, v≠u, are projection of x_v⊗(w_u^B−w_v^B). For each donor B coordinate p, let M_C(p) be K×Ccap matrix of projected col-relations, projection of x_v⊗(w_u^C−w_v^C) for u∈row p, v∈col u{u}. Assume all M_B full row K and all M_C full column Ccap (both ordinary nonempty generic opens by earlier distinct-neighbor reasoning, for the respective dimensions). Let B_q=ker M_B(q), dim Bcap−K and C_p^*=left-null M_C(p), dim K−Ccap. These are literal B-side relation surplus and C-side quotient shortage. Need fill U(K−Ccap) remaining cross directions by mixed transfer, using existing surplus V(Bcap−K).

## 2. Internal donor B deformation followed by external receiver tilts

Before any external tilt, perturb donor B marks within their OWN block:
    y_i(ε)=e_{p_i}+ε d_i,
where d_i arbitrary in donor B_D, C marks fixed at e_{q_i}, A fixed. The old row-overlap raw relation u,v same p now equals
    ε x_v⊗(d_u−d_v)⊗e_{q_u}
in the donor diagonal. Subtract ε times its expansion in the exact diagonal tangent basis from §1, using the CURRENT actual perturbed donor basis columns. This gives a true diagonal relation for sufficiently small ε, with expansion coefficients analytic and their ε=0 values calculated by the ordinary per-cell basis. The col-overlap raw relations (marks share C coordinate) remain EXACT true relations throughout internal B deformation (use actual y_u(ε) as B-arm direction). 
Now externally tilt all old B/C donor coordinates into aggregate receiver by η w_i^B and η w_i^C. In the row relation use the current actual z_u'=e_q+ηw_u^C as its C-arm direction, and in col relation use current actual y_u'=e_p+εd_u+ηw_u^B as its B-arm direction. Continue the subtraction coefficients from the internal exact relation (held fixed as η changes). The diagonal correction columns are transported as actual arm columns with their indicated fixed coordinate derivative directions e_p/e_q or fixed A coordinate direction. At η=0 the relation is exactly zero; divide by η and take limit. This is actual linear combination of literal tangent generators for every nonzero η, hence provides genuine cross leakage vectors, with O(η) receiver-receiver terms irrelevant to limiting full rank.

The row family has at ε=0 precisely its original B leakage and ZERO C leakage. The col family at every ε still has zero B leakage and analytic C leakage. Since internal B deformation does not change donor AC radial span, the B cross quotient is fixed (even if not needed). All foreign cross augmented full-rank pivots persist analytically, and C cross quotient has a moving pivot chart. M_B(ε) retains full row rank and M_C(ε) full column rank at small ε. Continue B-side kernel in ordinary rank pivot chart, and project C quotient further modulo its exact moving col-family image. The derivative at ε=0 of the C leakage on these continued kernel vectors is simply the C leakage derivative of row family evaluated at the ORIGINAL B kernel and C left-null rows; derivatives of those kernel/cokernel charts multiply its zero ε=0 C value. This justifies the finite mixed matrix below. No hidden assumption of independent orientation channels.

## 3. Exact transfer matrix formula

Let base row relation u,v share p0, with u at column q. Internal d_u−d_v at donor B coordinate p multiplies the diagonal vector x_v⊗e_p⊗e_q. For the cross C derivative at coordinate p, it contributes x_v⊗w_u^C minus the external-C derivative of the fixed diagonal correction basis for expressing that vector at (p,q). There are two cases.

* If (p,q) is OCCUPIED by mark i0, the chosen diagonal basis is its A-arm directions, so correction derivative is x_v⊗w_i0^C. 
* If (p,q) EMPTY, expand x_v in the literal A basis of that cell:
    x_v=Σ_{i∈row p} b_i x_i + Σ_{j∈col q} c_j x_j.
  Row-p terms use fixed C-arm direction e_q, hence give ZERO external C derivative. Col-q terms are B-arm e_p, giving Σ c_j x_j⊗w_j^C. (The other internal basis variations affect derivative coefficients only at higher ε order.)

Thus define L_{p,q;u,v} in A⊗C_R by
    ((d_u)_p−(d_v)_p) [x_v⊗w_u^C − correction],
where correction is x_v⊗w_i0^C in occupied case or Σ_{j∈col q} c_j x_j⊗w_j^C in empty case. The donor B coordinate is exactly p. This formula is the derivative of the genuine normalized row relation, not an independently settable Hom block. The w and d are shared old mark coordinates across all p,q; the coefficient c depends on actual A basis and no free replacement.

Project L to the K-dimensional C-side cross quotient at p, call the resulting full matrix T0(p,q) of size K×Bcap. Then the exact mixed transfer on old surplus/shortage is the block matrix
    T(p,q)= C_p^* T0(p,q) B_q,
where B_q written as matrix of kernel basis columns and C_p^* as matrix of left-null rows. Need rank U(K−Ccap). This is a finite rational shape gate with actual parameters x, w_B,w_C,d and receiver/filler data.

If T full row rank at some actual baseline with the above ordinary ranks, for sufficiently small nonzero internal ε, the C leakage of B-surplus kernel fills the entire moving C quotient modulo col-family image (divide those analytic kernel-combination columns by ε). At the same time row-family B image already full. Thus combined row+col relations fill BOTH cross missing spaces genuinely. Choose one actual small nonzero ε. Then at sufficiently small nonzero external η the normalized true tangent differences and original old columns give a full ambient tensor minor. For all donors use a shared ε,η and independent actual factors; full rank opens coexist. Donor diagonal full preserved, receiver true seed full, donor-donor baseline cross full preserved. This proves full at r0 m−K for EVERY m≥L, under this one shape gate and one receiver seed.

## 4. Finite exact mixed rank witnesses and lifting to any receiver aggregation

In a receiver of ONE base-grid block, choose its augmented pure marks as regular grid, with K chosen fictitious cells removed. Each B-side cross quotient dual basis at donor q: take inverse of true A basis comprising donor col-q A vectors and receiver row-β A vectors, select dual corresponding to a removed receiver mark at β. It vanishes all retained cross directions and pairs to 1 with its filler column. Analog C-side at donor p uses donor row-p and receiver col-qR. Thus exact quotient coordinates require only inverses of size a and true grid A input. Use these to construct M_B,M_C,T0 exactly, then kernel and cokernel rank charts.

Nine fixed shape certificates over GF1009 pass every base cross, M_B/M_C, diagonal empty-cell basis correct inverse, and T full row rank tests with actual x,w,d inputs:
    (a,k,l)    K∞    Bcap   Ccap   mixed rank/need
    (6,2,1)     5      6      4         3/3
    (9,2,1)    13     15     12        3/3
    (8,3,1)     8     10      6         8/8
    (12,3,1)   22     24     18       16/16
    (16,3,1)   41     44     36       20/20
    (10,3,2)   19     20     18       10/10
    (15,3,2)   46     48     45       10/10
    (20,3,2)   86     88     84       20/20
    (12,5,1)   16     18     10       36/36
Here K∞=ceil(a(a−2)kl/(k+l)^2)−1 is precisely eventual dimensional ceiling overshoot in the ray. Every coordinate condition is literal actual integer A, tilt, internal perturb data and coordinate B,C marks, and computations rational with unit denominators mod1009. Thus each nonzero minor proves true characteristic-zero gate. No modular polynomial identity or inferred pattern used. Raw actual inputs saved AOP-2-General-Grid-Orientation-Transfer-Exact-Raw1.json through Raw9.json and replay ...Transfer-Replay.js; nine checks executed twice (second generation same literal data, replay script loads supplied data and verifies).

For receiver aggregate L>1, specialize its augmented marks to L copies of the grid with these K fictitious fillers in just first copy. The mixed quotient is supported precisely in that copy, as other cross blocks full, and all w,d witnesses use receiver first-copy directions as needed. Same T gate nonzero. Consequently for arbitrary augmented receiver of L paired dimensions, the exact full-rank transfer condition is a nonempty rank open on all actual receiver/filler factors and donor variables. It can intersect any genuine receiver full-seed open on the r0 L−K true receiver marks, with fictitious fillers additional free actual factors. Thus each shape gate applies to EVERY L with such seed and all m≥L, not only one grid-format computation. This still does not produce the required critical seed for a given shape; it is a uniform correction transfer once seed supplied.

## 5. Scope and remaining general proof

This mixed redirection handles the previously missing O(a) asymmetry EXACTLY for the nine listed shape families once actual receiver seed supplied (and also any other parameters with same explicit finite rank gate). It does not prove T full for arbitrary a,k,l. Need a symbolic rank argument on T with genuinely shared internal shifts d_i and external tilt w_i, not treating T blocks independent. For fixed target p and empty source q, internal coefficient for relation u,v is d_u[p]−d_v[p], with distinct v at fixed q but overlap across q; shared differences prevent immediate full-Hom claims. The all-target projected matrix rank check above is genuine and useful conditional theorem, not a substitute for that general proof. Square k=l uses earlier direct capacity without T but still seed. No full AOP or arbitrary central claim.
