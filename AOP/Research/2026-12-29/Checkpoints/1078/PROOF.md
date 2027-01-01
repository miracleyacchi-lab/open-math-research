# All-axis perfect ordinary three-factor slabs: denominator 1/2/3/4 and unbounded largest-axis denominators

2027-01-01 JST. Actual marked-rank consumer on ANY chosen split factor, not only largest, using the newly complete q≤3 theorem and accepted width-four rank. No new tensor computation, no novelty claim. The new family below has unbounded minimum and arbitrary large reduced denominator on the largest axis, yet succeeds by middle-axis allocation.

## 1. Exact sufficient gate

Given any ordered three positive vector dimensions D,M,N with M≤N, M,N≥3, D≥3, S=D+M+N−2, R=DMN/S an integer. Choose D as split axis, with positive rational p=R/D=MN/S≥1. Let q be reduced denominator of p, so q|D. The following disjoint gates each imply ordinary all-ranks exact dim=min(DMN,rS):
- q=1: 2p≤M and, if D odd, also 3p≤N.
- q=2: 2p≤M.
- q=3: 2p≤M and 3p≤N.
- q=4: 4p≤M.

D need not be largest and no relation of D to M,N otherwise required. Testing the three possible split axes and using any sufficient gate gives true ordinary full-rank perfect proof. Failure of all these gates is NOT a defect assertion. For q1/q3, the condition 2p≤M is nonstrict; this includes equality cases not needed by sorted-largest prior proof. For q4, p need not be integral; q4 implies 4p integer ≥4.

## 2. Physical slab proof

As in accepted denominator-at-most-three proof SHA dcda24b23ffbabb4437ba3a87531e9dc74809ad9afc255065e512ed3f2c62354 and its complete small-middle extension SHA db5611c4754de72f5ffd33ff715d909457ac09c0c4ba4809027600ff7abcfa60, split the chosen actual D-factor into width 2 summands (q=1,2) and precisely one width3 if q1,D odd; all width3 if q3; all width4 if q4. Assign local block width h exactly t=h p ordinary marks and u=R−t outside marks as first-axis auxiliary fibers. All integers nonnegative; total ordinary R. Common actual independent core factors, each ordinary axis arm extends into other blocks as literal radial fiber, each tangent other arm stays in its own block. This is direct sum of marked child spans, not a formal variable projection. The actual raw child width
 t(M+N+h−2)+h u=t(M+N−2)+hR=hMN
by p S=MN. Thus any actual marked child with its exact expected rank is full. Each child's full rank open pulls back nonempty to common irreducible supported parameter product, because all core/own-block mark variables for that child independently free. Finite intersection nonempty. Then original rank R full ambient, entire ordinary all-ranks by removing/appending ordinary marks, raw dimensions R S=DMN and unrestricted rank-open.

## 3. Actual child gates including equality

Width2: t=2p≥2, t≤M≤N; both shared owner counts m=n=t, each ≥2 and within own dims, CP0883 exact central branch. Width4: t=4p≥4 and t≤M≤N; CP0848 exact actual theorem with only first-axis auxiliary count, any parity (here odd because denominator4).

Width3: t=3p≥3 integer, t≤N by gate, t≤3M/2 by 2p≤M. If t≤M, CP0899 exact independent-owner branch. If M<t≤N, write d=t−M,s=2M−t. For M≥7, d=1,2 gives s≥M−2≥5≥d+3; d≥3 gives s≥M/2≥3.5≥3, so accepted CP0935 actual middle perturbation fits. For smaller M:
- M3: t=4 only. Perfect identity 3MN=t(D+M+N−2) gives 9N=4(D+N+1), so N=4k,D=5k−1; t4 entails reduced q=3, 3|D, hence k≡2 mod3,k≥2,N≥8. CP0950 (3,3,N;t4;u,0,0), N≥6, is exact raw for all u.
- M4: t=5 or6. t≤N and N≥5; complete marked (3,4,N) classification n=t∈{5,6}, t≤N is raw corank ((12−t)N−5t−3u)_+ exactly. Hence zero. This includes t6 at 2p=M (not in previous strict largest-axis gate).
- M5: t=6 (d1,s4 accepted CP0935) or7 (d2,s3 new independently audited small-middle extension).
- M6: t=7 (d1,s5), t8 (d2,s4 new extension), t9 (d3,s3 accepted CP0935).
These exhaust integer t with M<t≤3M/2 and all consume exact real marked types. Nothing inferred from t beyond range.

## 4. Genuine unbounded largest-axis denominator family from middle-axis selection

For ANY integer k≥3 and integer m with 4≤m≤2k−1, define sorted dimensions
 A=2k+1,
 B=(k+1)m−2k+1,
 C=k m.
Then A≤B (because (k+1)m≥4k) and B≤C (because m≤2k−1). Sum S=A+B+C−2=(2k+1)m. Therefore perfect R=ABC/S=k B. On split factor D=B, other dimensions M=A,N=C, we have p=R/B=k integer, 2p=2k<A, 3p=3k≤C as m≥4. Thus q1 true actual all-ranks by §1. This proof applies regardless of parity of B: if a width3 child needed, CP0935 d=k−1,s=k+2 (k3 gives d2,s5, k≥4 d≥3,s≥6). All domains strict.

Largest-axis p_C=R/C=B/m has reduced denominator
 q_C=m/gcd(m,B)=m/gcd(m,2k−1).
In particular m=2k−2 gives q_C=2k−2 (unbounded as k grows), and q_C≥4. For k3 m4, q_C4 but largest-axis width4 population t=B=2k+5>A violates the largest-axis width4 gate. Thus genuinely extends tested largest-axis q≤3 or width4 gate. The family has arbitrarily large odd minimum; no assertion external literature or other existing methods had not already covered individual members. It is an independent ordinary proof consuming exact earlier marked geometry, not new finite tensor search.

Example k=3,m=4 gives (7,11,12), R=33. k=5,m=8 gives (11,39,40), R=195 and q_C8. More generally m=2k−2 has B=C−1 and C=2k(k−1), a near-balanced largest pair with small relative min; still actual arbitrary min growing and q_C unbounded. The exact q gate is sufficient for arbitrary prescribed dimensions, independent of this example family.

## 5. Boundary C=A+B−2 perfect (simple additional consequence)

For sorted 3≤A≤B≤C=A+B−2, R=AB/2, perfect means AB even. If B even, split D=B into widths2, p=A/2≥1; if p integer q1 and D even, or denominator2 q2, 2p=A≤M=A. If B odd then A even, choose D=A into widths2, p=B/2≥1 with denominator2, 2p=B=M; both actual gates valid. Thus every perfect root on this boundary is ordinary all-rank expected without assuming prior boundary upper. This consequence may overlap old boundary theorems.

## 6. Accepted dependencies

- CP0883 exact binary SHA1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a.
- CP0899 independent ternary SHAe21c35cfb2fa1627644885bc84d80be3f53c9fd3d03555dca89157a795236996.
- CP0935 middle ternary SHA5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7, clarification SHA81988f051356ede33e50461bfe5462e6832f78f97cd0d327797411c687f76364.
- CP0848 width-four actual source /tmp/aop-width4-parent/PROOF.md SHA a9ef67852ed56ae7cec30fbfcdf0782bfda074f8052f22136935bcadf4c33fc5.
- Complete marked 33C SHA f28ca84d5e7b4d0b5afea14486c116934f4056900ca1d5136d0b9617b82dc119, complete marked 34C SHA d0823299f9566567197df5b7ae9ffdba3a197536cce959f422bef7c59ba1c529.
- /tmp/aop-perfect-threefactor-denominator23-20270101.c2f2LC/PROOF.md SHA dcda24b23ffbabb4437ba3a87531e9dc74809ad9afc255065e512ed3f2c62354, independent math PASS.
- /tmp/aop-ternary-two-small-middle-residues-20270101.lnT456/PROOF.md SHA db5611c4754de72f5ffd33ff715d909457ac09c0c4ba4809027600ff7abcfa60, independently confirmed exact 6/6 raw replay and mathematics; independent audit SHA fcf370d4... .
This is symbolic arithmetic+common actual geometry; no new finite computations or H3/Lean. Independent mathematical review requested.
