# Arbitrary-order physical Hamming-neighbor composition of exact three-factor mixed ranks

30 December 2026 JST. PAPER theorem (not Lean). This is a composition theorem for actual pure tensors in the original factors. No tensor product of multiple factors is treated as an arbitrary vector in a physical direction.

## 1. Local input and physical splitting

Work over C. Fix physical vector spaces A,B,C of dimensions a,b,c≥2. Further physical factors D_j have dimensions d_j≥2 (j=1,...,l; l≥0). Write P=∏_j d_j, H=Σ_j(d_j−1), L=a+c−2, and D=a+b+c+H−2=b+L+H. The affine tangent dimension in the unsplit full Segre is D and ambient dimension is Pabc.

Split B=⊕_{i=1}^s B_i, dim B_i=k_i≥1. In every D_j choose a basis. Coordinate words v=(v_1,...,v_l) index P one-dimensional word lines. Write u~v if exactly one coordinate differs; every word has H neighbors. The tensor ambient is a direct sum of actual fibers A⊗B_i⊗C⊗e_v.

For each (i,v), take p_iv independent actual pure marks with A,B_i,C factors variable and all the D_j factors equal to the word basis vectors. Write R_v=Σ_i p_iv and r=Σ_v R_v. These are genuine pure marks in the full tensor product.

The full affine tangent span of these r marks decomposes as a direct sum over (i,v). Its (i,v) component contains exactly these three types of generators:
* p_iv true three-factor full tangent spaces from its own marks;
* q_iv=R_v−p_iv whole B_i radial fibers x⊗B_i⊗z from the B-arms of marks in other B blocks at the SAME coordinate word;
* s_iv=Σ_{u~v}p_iu actual simple A⊗B_i⊗C tensors from the D-direction arms of marks in the SAME B block at a neighboring word.

There are no other generators. Each listed contribution is itself a summand of a true tangent: its physical varied factor can be restricted to the indicated block or single basis vector. Thus the direct-sum equality is exact, not only a projection upper bound. Note especially that a change to both the B block and the word is not a tangent arm.

Suppose for every (i,v) its local three-factor rank is known to be max for the exact mixed input (a,k_i,c;p_iv,q_iv), i.e. the generic dimension of the first two groups is min(a k_i c,p_iv(a+k_i+c−2)+k_i q_iv). This includes p_iv=0 for every k_i,q_iv: pure AC tensors span their ambient, so generic q_iv of them have rank min(ac,q_iv), independently of B_i. For p_iv>0 use only a verified actual local theorem in its exact gates.

For each FIXED (i,v), those first two groups use disjoint mark sets, and the additional s_iv simple tensors come from yet other, mutually disjoint marks. All their relevant physical factors are independently variable for this fixed fiber. In the quotient by the first two groups, the images of simple tensors span, so adding generic s_iv simple tensors contributes the smaller of s_iv and the remaining codimension. Consequently there is a nonempty Zariski open in the original mark variables on which the component rank is

    min(a k_i c, p_iv(a+k_i+c−2)+k_i q_iv+s_iv).     (1)

Each nonempty open is on the SAME irreducible product of the physical mark variables. Its nonemptiness was shown separately using a disjoint set of inputs within the given fiber; no independence across DIFFERENT fibers is needed. The finite intersection is nonempty. On that intersection the direct sum has dimension the sum of (1).

Define

    d_iv=k_i(ac−R_v)−L p_iv−Σ_{u~v}p_iu .          (2)

The sum of all d_iv is Pabc−rD, since each own mark is counted H times in neighbor sums and b times through the same-word sum weighted by k_i. If all d_iv≥0 or all d_iv≤0, (1) sums to min(Pabc,rD). Thus the generic rank of the true full tangent tuple is the expected dimension at this r. This implication is exact; mixed signs only give the explicit achieved rank (a lower bound on generic unsplit rank), not a converse defect theorem.

An actual perfect rank rD=Pabc upgrades to expected rank at EVERY count: any subset of an independent perfect tangent tuple is independent, and appending arbitrary pure marks to a spanning tuple preserves spanning. If r is not perfect, do not infer both adjacent criticals from one sign.

## 2. Uniform density and precise perfect arithmetic

Suppose local p_i/k_i=σ is common, independent of the word; choose p_iv=p_i for every v. Then R_v=bσ and s_iv=H p_i. Equation (2) is

    d_iv=k_i[ac−σ(a+b+c+H−2)].

These signs always agree. Hence whenever all actual local gate hypotheses hold, the real generic tangent rank at the integer r=P bσ is expected. At ac=σ(a+b+c+H−2) all ranks are expected.

For example, uniform physical middle width k≥2 dividing b and p∈[k,min(a,c)] consume the approved arbitrary-width local theorem (exact rank for EVERY external q). The stronger approved integer-density local theorem also permits p=nk with 2n≤min(a,c) in its exact scope. For such integer σ=n, the perfect condition is

    c=(n/(a−n))(b+a+H−2).

Any positive integral compatible dimensions (with the chosen local gates) give all ranks for that arbitrary-order format. For the older statement of integer density, retain the exact actual local requirements, in particular no fictitious generic aggregate-vector arm.

We can also consume the approved moving central fractional local families: fix one such actual (a,k,p) with 0<p<ak, local all-q valid for c≥p+3k and k|(c−p)e0, e0=k−(p mod k), gcd(k,e0)=gcd(k,p). Retain ALL their other packet/arithmetic/parity gates from the source; do not assert them for all (a,k,p).

Put g=gcd(k,p), k=gK, p=gP0, Q=aK−P0>0, u=a+H−2. Require b=k j. The perfect equation becomes

    Q c=P0(b+u).

The exterior condition is exactly c=p+K n. Substitution gives

    Q n−P0 g j=P0 z,     z=(u−gQ)/K.               (3)

The necessary and sufficient integrality gates for (3) are K|(u−gQ) and gcd(Q,P0 g)|P0 z. Necessity of the first follows by reducing the original equation modulo K and gcd(P0,K)=1; the second and sufficiency follow from the elementary linear Diophantine equation. From any integral solution add positive multiples of

    (n,j) ↦ (n+P0 g/gcd(Q,P0 g), j+Q/gcd(Q,P0 g)).

Thus these gates provide arbitrarily large c,b, with c−p≥3k eventually, and the rank is perfect at r=P b p/k. If one extra dimension is adjustable, H can always be enlarged to meet the two congruences (choose z a suitable multiple and large). This is a true infinite arbitrary-order family, not an all-width theorem. Fixed extra dimensions may fail the displayed congruences.

Canonical moving local inputs include the audited odd positive numerator shift/even advance theorem at `/agent_notes/AOP-2-MovingCentralFractional-AllMixedLocalRank-OddNumeratorShift-EvenAdvance.md` and its other parity-family sources, with their exact conditions. This composition consumes their true local all-q conclusion only.

## 3. Nonuniform resonant Hamming-color theorem

Uniform local density is NOT necessary. Let some of the additional physical coordinate factors be selected and others held passive for the coloring. Let the passive degree be H_0=Σ_passive(d_j−1). Require the number of selected factors exactly L+H_0. Let their dimensions be d_j=q m_j, where q≥2 is an integer and each m_j≥1 is integer. Put M=Σ_selected m_j. Color each word by the sum of the selected coordinate indices modulo q. Every color has exactly P/q words. For a fixed word of color c and a selected coordinate axis, there are m_j neighbors of each other color and m_j−1 of its own color.

Take b=s k, s≥2 equal B blocks width k≥2. Choose positive integers n,h with 1≤h≤s. Choose a simple color×block incidence matrix X∈{0,1}^{q×s} with every row sum h and every column sum qh/s. This exists iff s|qh: in the cyclic sequence of s block labels, assign to row c the next h consecutive labels of the qh-label sequence (h≤s makes rows simple; s|qh gives equal column counts).

Set p_iv=nk if X_(color(v),i)=1, otherwise zero. Then R_v=hnk is constant, while local densities are in general NOT constant. Write χ_iv for the incidence bit. For every fiber, neighbor simple count is exactly

    s_iv=nk M(qh/s)−(L+H_0)p_iv+H_0 p_iv
        =nk M(qh/s)−L p_iv.

This explicitly nonnegative count is the selected neighbor count plus passive neighbors; each actual word is counted once. Since the selected count is L+H_0, the full H is qM−L and D=b+qM. The row count in (1) before ambient truncation is therefore independent of (i,v):

    p_iv(L+k)+k(R_v−p_iv)+s_iv
      =nhk(k+qM/s).

The actual local mixed theorem needed on an active fiber is exactly (a,k,c;p=nk,q_ext=(h−1)nk); inactive fibers p=0 are proved in §1. A sufficient prior gate is k≤nk≤min(a,c), k≥2, using the approved arbitrary-width local theorem. Alternatively the verified stronger integer-density theorem can be used with its exact conditions. If the gate holds, ALL signs agree, and actual expected tangent rank holds at r=P h n k for every such format. In particular, if

    ac=nh(k+qM/s),                                  (4)

r is perfect and all ranks are expected. No arbitrary dimension varying the number of selected axes is inferred.

A simple explicit unconditional family: choose arbitrary a,c≥2; choose k with 2≤k≤min(a,c); take n=h=1, q=s≥2, no passive factors; choose L=a+c−2 selected factors, and any positive integers m_j summing to ac−k (possible because ac−k≥a+c−2, equivalent to (a−1)(c−1)≥k−1, true for k≤min(a,c)). Let b=s k and each selected dimension d_j=s m_j. Then (4) holds and actual perfect rank is P k. This allows arbitrarily many factors as a,c grow, arbitrary s and arbitrary positive compositions of ac−k, includes strongly nonuniform own counts 0/k, and does not rely on the perfect-exterior moving-family input. All full tangent arms used above are original physical directions.

For passive extra factors, the same theorem holds when the number of selected axes equals L+H_0 and the positive composition is large enough. General incidence and (4) are exact, not just a dimension heuristic.

## 4. Four physical factors: exact adjacent nonperfect rank from unit signed remainder

Separate corollary not requiring B splitting. Four-factor dimensions (a,b,c,d), d≥2, three-factor tangent dimension D3=a+b+c−2, V=abc, assume true generic p independent three-factor tangent spaces (rank pD3). Let

    ε=V−p(D3+d−1) ∈ {−1,0,1},   p≥1.

Then all ranks in this four-factor format are expected. Coordinate-split the last physical factor into d lines. The Hamming graph is complete; each external neighboring mark supplies one true simple A⊗B⊗C tensor in every other fiber.

ε=0: p marks in every fiber give perfect by §1.
ε=1: p in every fiber give total codimension d, one per fiber. The actual floor is dp and ceiling dp+1 since 0<d/(D3+d−1)<1. Append one actual pure mark in any ONE word. Its last-factor arm supplies a simple tensor to each other word and its own tangent contains that same pure three-factor tensor. Generic choice outside each fixed residual hyperplane is possible (pure tensors span); finite common opens on the one new mark fill all d codimension-one quotients. Thus true ceiling spans.
ε=−1: actual ceiling dp spans from uniform count. Remove one mark from one designated word, leaving p−1 there. In every other word the dimension count decreases by exactly one, so the own p true tangent and outside simple-point groups are now independent of total rank V. In the designated word the count is V+1−D3≤V, with p−1 independent own tangents by subset of the p witness and independent new external simple points. All finite opens coexist on the actual tuple; true floor dp−1 independent. This works even when p=1.

There are infinite genuinely nonperfect families consuming the approved moving central local theorem: put b=k, fix its actual (a,k,p) gate data with gcd(p,ak)=1. Choose arbitrarily large c satisfying c≡p mod k (stronger than its perfect-exterior condition) and ak c≡ε mod p (ε=±1). CRT applies because gcd(p,k)=1, gcd(p,ak)=1. Put

    d=(ak c−ε)/p−a−k−c+3.

It is integral, grows unbounded (ak>p), and is eventually ≥2; c−p≥3k eventually. The local pure p tangents are independent because the equation gives pD3=V−ε−p(d−1)≤V, and the actual local all-q theorem includes q=0. The unit-remainder proof then gives all ranks (both adjacent criticals) in each such format despite nonperfectness. The coprime and ALL original local gates must be checked for any chosen data. For instance a=7,m=3,t=2,s_shift=1,K=9 (so k=72,p=253) from the audited odd-shift even-advance theorem meets gcd(p,ak)=gcd(253,504)=1 and its listed fixed size/parity gates; q_B=4 even. The notation s_shift here is the numerator shift, not the B-block count in earlier sections.

No arbitrary-r or full AOP classification is claimed outside these exact composition, perfect, and unit-remainder gates.
