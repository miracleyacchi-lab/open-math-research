# RECT-H3 G36: sparse fixed-label peeling, linear dimension threshold and singleton negative transfers

2026-12-15 JST. Work on the negative-budget side; the common ledger already records the entire canonical positive region as closed. All results below are sufficient conditions for H3, not a proof of the full conjecture. We use the pinned actual-row geometry of G34/G35 and PARITY_FREE_PEELING.

## Definitions

Strict format 4<=a<=b<c<(a-1)(b-1), L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, sigma=RL-cE and f(i)=i(L-i+1). Canonical negative index s>=1 satisfies sL<E<f(s+1). Set t=s+1, delta=f(t)-E>0, J=tL-E=t(t-1)+delta, W=s(s-1), H=J-W, L=qJ+rho, 0<=rho<J, u=tc-R, v=c-u. Thus J<L, q>=1, kappa_s=E-f(s)=L-H and uL=cJ-sigma. When u<=0 all slices can own at least t labels, so the ordinary per-slice generic scalar rank (E<f(t)) gives H3. Otherwise 0<u<c. Use u low groups of s labels and v high groups of t labels as in PEELED_TRANSFER.

## 1. Sparse fixed-label lemma

An ordinary star of half-weight z, 1<=z<=s-1, has centre at index z and leaves 0,...,z-1 in a fixed ordered repeated set. Only z+1 labels occur. The properly divided rows are exactly those of G34/G35, so the two directed edges per leaf are distinct actual tests and there are 2z of them. Fix ONLY the labels incident to the actually received stars at the target, not all s labels of every sending group. In a given source the prefixes are nested; the union is one prefix of length at most s (if the source is an assigned high, use its entire size-t fixed block instead). For every star
  z+1 <= 2z,   (z+1)^2 <= (s+2)z,
the second inequality follows from z+2+1/z <= s+2 for 1<=z<=s-1. Hence, if P directed ordinary/bridge tests are required, and at most one surplus ordinary test is kept temporarily for parity rounding, the extra fixed genuine labels from ordinary stars are at most P+1, and the sum of containing square sizes squared at most (s+2)(P+1)/2. These are bounds on containing rectangles, not independent arbitrary test rows.

An assigned high's exceptional/repeated 2s directed entries are contained in its size-t square; merge its received repeated stars into this very rectangle if also an ordinary supplier. In a paired receiver the G34 shared weight-one normalization uses one separate padded 3-square (and at most four extra fixed labels); no shared template is permitted to send its ordinary part to either endpoint and no partner group supplies an ordinary star there. The selected normalized diagonal, bridge cell and partner/leaf radials are exactly the distinct cells in G34 §7. The special centre remains unscaled on every lift. All labels not fixed in these rectangles are exterior, even if they belong to a sending source. Their pair variables have not been constrained by the conditioning: the first/second vectors at different actual labels are independent variables. The membership of a label in a source is a third-coordinate routing decision and imposes no first/second-coordinate equation. This is the key saving from the preceding bound s^2(P+1)/2 to (s+2)(P+1)/2.

Here is a reusable exact numerical gate. Suppose a valid labelled G35-type allocation gives each receiver l_i private highs and P_i=max(0,kappa_s-l_i H) ordinary tests, with the optional parity overage described above. Define
  ell=max_i l_i, M=max_i P_i, Dmax=max_i(kappa_s-2s l_i-P_i).
For s>=2 put p=M+1, Cfix=4, Csq=9, Csize=3, nmax=max(t,3). (For s=1 there is no auxiliary star; p=Cfix=Csq=Csize=0, nmax=t.) Put
  A=a-s, B'=b-s, N*=R-s-ell*t-p-Cfix.
Assume either rectangle test
  (i) nmax<=A and ell*t+p+Csize<=B',
  (ii) 2*nmax<=A and ell*t^2+(s+2)p/2+Csq<=A B'.
These imply independence of all selected fixed cells, by the two independent-rectangle criteria of NEGATIVE_TRANSFER. Dummy vectors for padding the normalized 3-square are only used in this rank proof and impose no additional radial test. Ordinary prefixes from the same donor are merged, distinct genuine groups are disjoint, and the private assigned highs account for all overlaps with their repeated stars. Thus after fixing actual incident labels the available F space is exactly N+D0, where N>=N*, D0=kappa_s-2s l_i-P_i<=l_i delta. If a parity-rounded ordinary edge is ignored, still fix its incident labels; N+D0 is unchanged as the count of fixed radial tests increases by the same amount that N decreases. The true tests consist of the fixed radials plus the selected 2s l_i+P_i extra cells. The shared normalized special radial replaces, rather than adds to, its corresponding original one.

In addition assume
  N*>=Dmax+2, N*>delta, R-1>L.
If ell>=2 further require
  2t<=a, N*>=4a-6, f(2t)-E>=Dmax+3,
  N*-Dmax-ell(2(a-t)-1)-(b-2t)>0.                 (G)
Then the normalized local rank argument of G34/G35 applies. We check why no whole-group fixation is needed there. For each assigned high the same full t genuine marks are fixed, hence for fixed F its unique lift G_j has affine pre-exterior dimension at most N-delta, after imposing the other fixed radials. Their projections are independently generic; the normalized special centre plus two anchors impose two diagonal and one off-diagonal independent cells exactly as in G34. The two-high homogeneous bound is [N+E-f(2t)+1]_+, allowing omission of the special centre. Conditions (G) bound this by N-(D0+2) and make the varying-ratio difference N-D0+(h-2)delta-h(2(a-t)-1)-(b-2t) positive for every h<=ell. The fixed-label space and the remaining freely generic exterior pairs satisfy literally the same exterior incidence argument in PARITY_FREE_PEELING: independent evaluations give dimension <=D0-l_i delta-1<=-1; constant-ratio and varying-ratio dependent strata also have strictly negative relative projective dimension. Rank one is excluded by R-1>L even without the normalized centre; proportionality or zero lift is excluded by forcing one more genuine t-th mark beyond the s owners (delta>=1). For ell<=1 no rank-four or two-high gate is needed: if there is one lift, F has rank>=2 and G is not proportional, so their two bidegree-(1,1) equations on each independent exterior pair have codimension >=2. The independent-incidence bound is again N+D0+N-delta-1-2N<=-1. If l_i=0 then D0<=0, and ordinary independent scalar conditions on N variable generic radial products fill the residual. This proves separated injectivity. Persistence of the shared normalized determinant at nonzero normalization parameter and the finite intersection of opens on the same actual pair space are exactly as G35. Hence the real tangent span is full, with the integer grid witness by total degree <=2abc. This proves the exact gate.

## 2. G36A: linear dimension threshold for the two G35 arithmetic gates

For s>=6, replace the former a>=4s^2+40 by either
  a>=4s+12 (every s>=6), or
  a>=3s+2 (every s>=12).
Under either bound, G35 gates A/B imply H3:
 A. G=J-rho<=(q+1)W and 3u<=2c;
 B. G>(q+1)W, Z=max(0,(q+1)u-c), P0=qW+rho, ZP0<=cW and [P0 even or 3Z<=2c].
Here 0<rho<J as in G35. All gcd/slack and parity combinations covered by those gates remain covered. We only replace dimension conditions; the s=2..5, a>=40 result remains intact.

Proof. Reuse the entire G35 integer packing, including its Z<=2 treatment. We check each dimension inequality that this packing and the actual-label replacement use. Write J0=s(s+1)+1<=J<L. In the first regime L>=8s+22 and
 c/L>ab/(tL+1)-1 >= a/(2(t+1/L))-1
 >= (2s+6)/(s+1+1/L)-1 > 1+3/(s+1).
Since 2/J+2(s+1)/L < 2/J0+2(s+1)/(J0+1) < 3/(s+1) (multiply by s+1 and upper-bound by 2+4/s<3), this proves c>L+2q+2s+2. Also c/L>1+2/(J-1) implies u>c(J-1)/L-1>J, using 0<=sigma<L+c. In the second regime a>=3s+2, b>=a, so ab>= (3s+2)(L-3s). With L>=s(s+1)+2 and s>=12,
 ab/(tL+1) >= (3s+2)/(s+1)*(1-3s/L)/(1+1/((s+1)L))
 >= (38/13)*(10/13)/(1+1/(13*158)) > 2.24.
Thus c/L>1.24, also exceeding 1+2/J0+2(s+1)/(J0+1) and 1+2/(J-1) for every s>=12. Both regimes therefore have u>J, the exact Hall bound, and c>L+1 so 2(L+1)<=cW. These are all numerical properties of c used by the G35 abstract allocation and its Z<=2 parity treatment; the number 2.32 in the old proof was just a sufficient bound for these.

For the sparse rectangle lemma use ell<=q<=L/J, M<=L. In both regimes 2*nmax<=a-s. For a>=4s+12, A>=3s+12, B'>=3L/8; for a>=3s+2 and s>=12, A>=2s+2, B'>=(1/2-1/(s+1))L. In particular AB'>=(s-1)L in the second regime and AB'>=(9s/8+4.5)L in the first. On the other hand
 ell*t^2+(s+2)(L+1)/2+9 <= ((s+2)/2+9/7)L+(s+2)/2+9.
This is less than both respective lower bounds (s>=12,L>=s(s+1)+2 in the second; s>=6,L>=8s+22 in the first). Thus the containing squares are independent for every receiver and the exact gate holds.

For the remaining numerical inequalities use
 N*>=R-s-qt-L-5 > ab-(s+2+t/J)L-s-5,
 Dmax<L, delta<J<L, ab>=aL/2.
For a>=4s+12 the bound is >(s+4-t/J)L-s-5>4L; for a>=3s+2 and s>=12 it is >(.5s-1-t/J)L-s-5>4L. Thus N*>4a-6, N*>=Dmax+2, N*>delta, R-1>L. Also 2t<=a and f(2t)-E=t(L-3t+1)+delta>L+3 in both regimes (L>=8s+22 or L>=s(s+1)+2). Finally
 N*-Dmax-q*(2(a-t)-1)-(b-2t)
 > (1-4/J)ab-(s+4+t/J)L-s-5.
For the first regime the coefficient lower bound after substitution ab>=(2s+6)L is
 s+2-(9s+25)/J0 > 0,
indeed >1 for s>=6. For the second regime substitution ab>=(1.5s+1)L gives
 .5s-3-(7s+5)/J0 > 2
for s>=12. Thus (G) holds for every receiver. All estimates are universal inequalities, not interpolation from a finite range. G35 actual-row provenance and §1 conclude H3.

## 3. G36B: more flexible arithmetic gate, not requiring either old G35 coarse inequality

Let s>=2, 0<rho<J and 0<u<c. Choose any integer k with 0<=k<=min(u,c-qu). Give k receivers q private highs and the other u-k receivers q-1. Their ordinary demands are P1=max(0,(q+1)W-(J-rho)) and P0=qW+rho, respectively. In particular the chosen q-high allocation may overfill; those first-order rows are retained. Require total P<=cW. This need not use k=ceil(u rho/J) or maximal k.

If an odd number of P_i are odd, round one of those upward by one (since cW is even, the budget remains sufficient). Let O be the remaining even-size set of odd endpoints, 2d=|O|. Subtract one directed test for each endpoint. Let B_i be the resulting even directed demand divided by two; add the waste bin B_*=cW/2-d-sum B_i>=0. Reserve d short templates of ordinary half-weight T=W/2-1 and one shared unit, and c-d full templates of half-weights 1,...,s-1. For s=2 the short list is empty, so all remaining items are units.

For s>=3 require that d whole short lists can be placed into these half-bins, including waste, with the following explicit rules:
- For d=0 there is nothing to place.
- For d>0 there is at least one placed list in a bin outside the odd endpoint set, OR d>=2 and the lists occupy at least two distinct bins.
- After placement, the number n of positive ordinary bins (not counting waste) satisfies c-d>=n.
These are arithmetical sufficient conditions only. They use no Gi/F rank oracle. For example test capacity floor(B_i/T) including waste, reserve one packet in a nonendpoint bin or two at distinct endpoints if no nonendpoint capacity, then prioritize exact multiples to empty as many ordinary bins as possible and fill the remaining short packets. This is the deterministic tested algorithm in check.py; any permitted placement is valid, and unsuccessful greedy placement alone does not assert impossibility.

For the short templates, Hall assigns two endpoints to each: each template excludes at most the one receiver at which its ordinary list was placed; waste excludes none. A proper subset of templates collectively sees >=2d-1 endpoints; all templates collectively see every endpoint by the second placement rule. Hence ordinary destinations and bridge endpoints are separated. For s=2 any pairing works. Then pack the full remaining templates by descending half-weight z. Smaller full items sum to at least (c-d)(z-1)>=n(z-1); with the current item of weight z, free capacity exceeds (n+1)(z-1). One of the n active ordinary bins or waste must accept it. For z=1 total free capacity suffices. This proves the exact simultaneous allocation. Require c>L+2q+2s+2 for G35's actual label bijection; each full or short template forbids at most 2q+2s sources, each source at most L+2 templates. For this count, each target receives at most (L+1)/2 whole ordinary stars (P_i<=L, parity overage <=1), and partner exclusions are unchanged. Thus finite Hall applies, regardless of whether the short list went into an ordinary bin or waste (unused crosses can be sent to some arbitrary vector or omitted). Finally require the exact §1 geometry gate for these l_i,P_i. This proves H3 for this new explicit arithmetic+geometric gate; it can work with smaller a than G35, with 3u>2c, or with smaller c-B than u provided most residual bins are empty. No assertion is made that every admissible parameter satisfies it. In a perfect budget, overfill cannot be made free by a fictitious waste bin.

## 4. G36C: singleton negative region

Let s=1, t=2, L<E<2(L-1). Now W=0, J=2L-E=2+delta, Y=L-J. With u=2c-R>0, v=c-u, put ell=ceil(Y/J). If v>=ell*u assign ell distinct private size-two donors to each size-one low receiver, using genuine first-order weights (0,1) and no ordinary stars. All disjoint donors are filled at order zero. The receiver needs Y dimensions; every high contributes J before projection; the fixed two directed crosses give D0=Y-2ell<=ell*delta. Use §1 with s=1, P=0 and N=R-1-2ell. The formulas are not the s>=2 peeling theorem (which excluded s=1); they are the same actual local lifted equations with no unused second-order crosses. Each paired donor has exactly the two fixed cross entries, in a 2-square. The rank-one/proportionality argument is valid for s=1: a nonzero F would then kill two genuine marks, impossible because E<f(2). For ell=1 the direct two-equation incidence of §1 suffices. For ell>=2 the cited constant/varying-ratio proof concerns t>=2 and only uses the displayed numerical hypotheses in §1 here; no s>=2 inequality is needed. This proves the stated explicit numerical gate for arbitrary s=1 formats.

A simple family: every integer d>=3, n>=2, let
  a=d+2, b=d(2n-1), c=d^2 n.
Then L=2dn, R=d^2(2n-1), E=2b, J=2d, sigma=0, u=d^2, v=d^2(n-1), ell=n-1. These are strict formats: a<=b, c>b since dn>2n-1; c<(a-1)(b-1) follows by subtracting c to get d(d+2)n-(d+1)^2>0. (The latter equality is (d+1)(d(2n-1)-1)-d^2 n.) E>L since n>=2; E<2(L-1) since d>=3. R(L+c)=abc by substitution, so R is the exact critical rank. The donors fit exactly. A=a-1=d+1>=4, B'=b-1, and 4ell<=A B'; hence the fixed squares are independent. N=R-1-2ell>=3d^2-3>4a-6, N>=D0+2 and N>delta=2d-2, R-1>L. Also f(4)-E=4dn+2d-12>D0+3 (or >=, either suffices), where D0=2(d-1)(n-1). The last gate equals
 N-D0-ell(2(a-2)-1)-(b-4)
 = n(2d^2-6d+1)-d^2+5d+2
 >=3d^2-7d+4>0.
The slope in n is positive for d>=3. Thus every such format has a full genuine tangent witness, without finite-dimensional extrapolation, and n,d are unrestricted above. Some of this two-index family may be covered by other general results; the s=1 private high construction supplies another proof, not a literature-priority claim. This does not solve the arbitrary s=1 residue: v may be insufficient for indivisible whole private donors, notably at perfect nonzero remainder, where shared transfer between neighboring lows remains unresolved.

## 5. Explicit perfect negative family beyond the old G35 dimension gate

For every integer s>=12 set
 a=3s+2, L=(9s+1)(s+1), b=L-3s, c=(2s+1)(9s+1), R=(2s+1)b.
These are strict formats: b=9s^2+7s+1>=a, c-b=s(9s+4)>0, and c<(a-1)(b-1) follows by direct expansion. Since L+c=a(9s+1), the displayed R is exactly abc/(L+c), with sigma=0. E=(s+1)b gives sL<E<f(s+1); J=3s(s+1), q=3, rho=s+1, u=(2s+1)3s. Indeed L=3J+rho. Thus
 G=J-rho=3s^2+2s-1,
 3W<G<=4W,   3u<=2c.
The upper G inequality is s^2-6s+1>=0. Therefore G36A applies at precisely a=3s+2. The old G35 dimension threshold fails, and the earlier parity-free gate G<=qW fails as well. This supplies an unbounded exact-budget family for s itself unbounded, not an assertion of novelty against every earlier theorem (some large s may be covered by other routes).

Also (a,b,c)=(40,40,223), s=5, has L=78,J=54,q=1,rho=24,W=20,G=30,u=152,c=223. Both P0=44 and P1=10 are even, so with k=68, B=0, the new arithmetic allocation works even though 3u=456>446=2c (and G>qW+2). The §1 numerical gate passes exactly. This illustrates removal of an actual coarse packing gate even at a dimension allowed by G35.

## Scope
The exact gate is checked by the included arithmetic/packing replay on selected formats, separate from the analytical rank argument. It is not a generic full-rank numerical verification of all formats. All geometric dependencies are pinned in DEPENDENCIES.md. No Lean, independent external audit, submission, or all-H3 claim. The arbitrary negative primitive block and residual gates remain open.
