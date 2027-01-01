# Arbitrary A>=4 nonperfect near-3 aspect: literal cyclic mixed population proof
2027-01-02 JST. Exact unbounded-minimum-index family, not only perfect A-slot forms. Uses accepted genuine two-binary Cauchy augmented local blocks (m physical owners over m−1 last axes, all ordinary, H>=2 etc.), intrinsic owner relabeling, and earlier cyclic pure padding theorem. No Lean or numerical rank. Peer pending.

For A even A=2n, n>=2:
 k=3n²−4n+1, beta=3n−2.
For A odd A=2n+1, n>=2:
 k=6n²−3n, beta=3n−1.
Set b=2k+beta,c=6k+beta−1,t=b+k=3k+beta. Format (A,2,b,c), with A<=b, all core populations t,t−1 valid t<=min(c,2b). This is arbitrary A≥4 (one explicit shape per A) and genuinely nonperfect; b grows quadratically in A, aspect c/b→3 as A grows. Not a statement fixed-A all aspect.

## Literal critical ranks and true slot capacities
Affine tangent width S=A+b+c−1=8k+2beta+A−2, ambient N=2A b c. Put
 H=tS−2bc=(3A−2−2beta)k+A beta,
 C=c−2k=t+k−1=4k+beta−1,
 ell_-=floor(A/2)+1, ell_+=ell_-−1.
Our explicit k,beta give H=C+ell_-. Hence H−S/2=ell_-−A/2 equals1 (even A), 1/2 (odd A). Then N/S=At−A H/S, and A H/S strictly between floor(A/2) and floor(A/2)+1 since S>A. Literal R_-=At−ell_-, R_+=At−ell_+.

Split A-factor into A true coordinate slots, ell low slots population t−1, A−ell high slots population t. Core (2,b,c) rank as accepted Cauchy proof: source own-core kernel dimensions K_h=t k,K_l=(t−1)(k−1). Target high/low row/last quotient dimensions r_h=b−k=k+beta, J_h=c−t=3k−1; r_l=b−(k−1)=k+beta+1,J_l=c−(t−1)=3k. Numerical target true coker after all incoming pure radial labels independently added would have dimensions
 Q_h=r_h J_h−(R−t), Q_l=r_l J_l−(R−(t−1)).
We prove actual augmented and filler rank below; do not presume incoming independence for upper. Exact algebra:
 Q_h−K_h=−H+ell,
 Q_l−K_h=−H+ell+C,
 Q_h−K_l=−H+ell+C.
Hence lower ell=ell_-: cross high→low,low→high both equality; low→low Q_l>=K_l. Upper ell=ell_+: cross both −1 (source kernels exceed target numerical coker by1), high→high Q_h<K_h.

Choose actual cyclic derangement of A slots. Lower has high count <=low count, with 2 extra lows for even A and1 for odd: alternate highs/lows and insert extra lows, so only cross and low→low edges. Upper even equal counts alternate; upper odd one extra high gives one high→high edge. No forbidden edge.

## Actual directional augmented independence for all used edges
For source population t' and source augmented columns s=a+1 (high k+1, low k), target row r (above), last J (above), choose blocks of m_0 physical source owners over m_0−1 actual last axes, with
 m_0=ceil(r/(r−s)).
Here r−s>0, m_0>=2,m_0<=r; Hlocal=r−a>=2. This is exact prior mixed local rank theorem for every m_0<=r, after unbounded-block and H2 finite-ε completion (actual intrinsic owner relabeling). Because m_0 s<=(m_0−1)r, each mixed block independent. Put delta=t'−J. If m_0 delta<=t', assign delta disjoint mixed blocks and t'−m_0 delta singleton owner groups. Uses exactly J axes; both block types independent; all selected source owners actually designated ordinary in own rank witness, no extra-chart restriction, common actual row/last opens intersect. Actual independent source last lift since all J axes covered and t'<=c.

Check m_0 delta<=t' in every used case:
 high→low r=k+beta+1,s=k+1,delta=beta; m_0 delta<=k+2beta+1<=3k+beta (beta+1<=2k).
 low→high r=k+beta,s=k,delta=beta; m_0 delta<=k+2beta<=3k+beta−1 (beta+1<=2k).
 low→low r=k+beta+1,s=k,delta=beta−1; m_0 delta<=m_0(beta+1)<=k+2beta+2<=3k+beta−1 (beta+3<=2k).
 high→high (upper odd only) r=k+beta,s=k+1,delta=beta+1; m_0 delta<=(beta+1)(k+2beta−1)/(beta−1)<=3k+beta, equivalent (2beta−4)k−beta²−2beta+1>=0. For odd n>=2 beta>=5,k>=18 and explicit formulas make strict; e.g. k>=beta²/2 (6n²−3n >= (9n²−6n+1)/2), then (2beta−4)k>= (beta−2)beta²>=3 beta² > beta²+2beta−1. All other inequalities follow directly from beta+3<=2k for both parities and n>=2.
Thus each used edge has actual independent source augmented list (t' actual source radial labels + actual source core-kernel derivative t' a columns) in target core quotient.

## Disjoint actual pure padding and global derivative
For any target with its prescribed predecessor source, all remaining A−2 slots supply disjoint actual pure radial labels (not used in predecessor core relation basis). In this edge witness they can be chosen successively to increase target core quotient rank until either all added or quotient full, because pure products span and hence projections span actual quotient. Combined count = source K + R−target_population. By earlier exact Q inequalities, lower combined list independent in true target quotient; upper combined spans true target quotient. Directional property is intrinsic nonempty rank-open on ALL original unrestricted core point tuples and prescribed physical rates; separate sparse witnesses for other labels need not coincide, finite opens intersect. For lower this proves all incoming pure radials independent modulo own core and hence full split kernel exactly own core kernels. For upper no assumption of incoming independence needed; true target split coker spanned by predecessor own-core-relation derivative modulo actual combined incoming/core.

Move each original owner's split coordinate e_i to e_i+tau lambda_owner e_successor, same physical rate across its tangent columns. Own core kernel relations differentiate only into successor (literal index); at common tuple lower induced derivative on full split kernel injective by each actual edge, upper induced derivative from direct sum of own core kernels onto entire true split coker by each edge. Finite pivot-Schur gives actual lower full column and upper full ambient rank, Terracini subset/append gives all ranks.

No claim arbitrary A,b,c; explicit nonperfect family for each A>=4, near-3 aspect. A=3 fixed unbounded family already separately. No official submission or Lean.
