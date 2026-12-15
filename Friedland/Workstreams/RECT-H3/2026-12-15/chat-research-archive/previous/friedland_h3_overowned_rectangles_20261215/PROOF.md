# RECT-H3 — joint crossing receivers beyond the independent-marked-axis range

2026-12-15 JST. **Partial result; unrestricted H3 is not proved.** Continue `friedland_h3_joint_receivers_20261215/PROOF.md`, read in this turn. The earlier `friedland_h3_rank_incidence_PROOF.md` (library result, section 2) already gives a general graph-evaluation incidence bound and a half-width sufficient condition with a bound on the total rectangle sizes. Here we use the full rectangle codimension, sharpen it by within-group independence, remove the total-size bound in the half-width sector, identify the actual full receiver quotient with crossing tests in the saturated sector, and give arbitrary-count joint transfer and multi-sender routing consequences. The stated H3 family has both M>a and, in part, local width d>a. No priority assertion relative to all historical papers or notes. The exact target is the original strict H3. The current residual web page did not load. No Lean, official submission, GitHub write or full archive audit.

## 1. Notation and exact receiver quotient

Work over C. Let a,b>=4, L=a+b-2, R<=ab-L, E=ab-R. Take R genuine generic radial pairs (x_i,y_i). W consists of the bilinear forms vanishing on all these pairs and K_i is its subspace vanishing on x_i x B and A x y_i. Generically dim W=E and dim K_i=E-L. For any group S of s<=min(a,b) marked labels, let D_S=intersection K_i over S. Its dimension D(s)=[E-sL+s(s-1)]_+ follows by quotienting both independent own spans and imposing R-s free rank-one scalar tests. Fix a sender S of size s<min(a,b) and disjoint receivers T_j of sizes t_j>=1, disjoint also from S, with M=s+sum t_j<=R. Each t_j<=min(a,b). There is NO assumption M<=a or M<=b.

For a receiver T of size t let Q_T=(direct sum_(i in T) W/K_i)/diagonal image W. Its dimension is tL-E+D(t). Define a map Q_T -> C^{t(t-1)} whose (i,l) coordinate for i!=l is H_i(x_i,y_l)-H_l(x_i,y_l), where H_i is a representative. The expression is well-defined modulo each K_i and the diagonal W. It is surjective: W/K_i identifies with arbitrary row and column contractions at the own vectors, subject to the shared diagonal being zero (both spaces have dimension L and the map is injective). As the t own vectors on each side are individually independent, those contractions can prescribe the t-1 distinct off-diagonal values in the own row and those in the own column independently. Thus all ordered crossing differences can be prescribed. If E>=tL-t(t-1), the quotient dimension equals t(t-1), hence the map is an isomorphism. This argument uses independence WITHIN each receiver, not independence between receivers.

For fixed distinct lambda_i within each T, a joint transfer from D_S into the direct sum of Q_T has components [(lambda_i F mod K_i)_i]. Composing with the crossing projection yields (lambda_i-lambda_l)F(x_i,y_l). Thus the joint transfer rank is at least the rank of the common crossing evaluation map on D_S. Equality holds if E>=t_j L-t_j(t_j-1) for every j. Distinct nonzero differences suffice; no generic independent entries have been substituted for genuine factors.

## 2. Rectangular evaluation lemma for arbitrary number of groups

Project both factors modulo the sender own spans. Write A=a-s, B=b-s and N=R-s-sum t_j>=0. The kernel of crossing tests on D_S consists of forms on C^A x C^B vanishing on N independent-parameter rank-one pairs and every entry of each t_j by t_j rectangle of pairs. The t_j labels in a rectangle give its t_j first vectors and t_j second vectors, so its diagonal entries are already the corresponding original radial constraints. All groups have disjoint factor parameters; their spans in the ambient spaces are allowed to overlap. Assume t_j<=min(A,B). Restrict to the nonempty open where each individual rectangle has independent vectors on each side.

For a fixed nonzero form F of rank r, 1<=r<=min(A,B), let j be the dimension of the image under F of the t first vectors in one rectangle. Necessarily max(0,t+r-A)<=j<=min(t,r,B-t); the left inequality follows by intersecting the t-plane with the radical of dimension A-r, and the right includes the requirement that t independent second vectors fit inside the (B-j)-dimensional annihilator. The first-vector rank-j locus has codimension (t-j)(r-j), by the determinantal rank formula in r by t matrices (projection onto the rank-r image is a surjective linear map). The second vectors then cost tj conditions. Restrictions to the independent-vector opens cannot lower the codimension. Thus the fixed-rank rectangle costs at least

    C_r(t)= min_{max(0,t+r-A)<=j<=min(t,r,B-t)} ((t-j)(r-j)+tj).

An empty interval excludes that rank stratum entirely. The N independent scalar pairs each cost one: a nonzero bilinear form has a proper hypersurface as its zero set. The projective rank-r form variety has dimension r(A+B-r)-1. Standard incidence and generic fiber dimension estimates therefore show that the generic joint crossing nullity is at most

    H = max(0, max_r [r(A+B-r)-N-sum_j C_r(t_j)]),          (1)

omitting r with an empty interval. The dimension-count lower bound is [AB-N-sum_j t_j^2]_+. These assertions count only actual factor variables and are valid also for arbitrarily many groups and arbitrary total number of labels. The sharpened interval is not needed for the following closed formula.

**Theorem A (half-width rectangle regime).** If 2t_j<=min(A,B) for every j, the generic crossing nullity is exactly

    [AB-N-sum_j t_j^2]_+ = [D(s)-sum_j t_j(t_j-1)]_+.       (2)

There is no bound on sum_j t_j^2. Proof: enlarging the admissible j interval to 0<=j<=min(t,r) gives minimum cost t^2-floor(([2t-r]_+)^2/4). For 0<r<2t, from A,B>=2t we obtain (2t-r)/(A-r)<=2t/A and the analogous inequality for B. Thus the lost codimension is at most t^2(A-r)(B-r)/(AB). For r>=2t there is no lost codimension. Consequently C_r(t)>=t^2 f(r) with f(r)=r(A+B-r)/(AB) in (0,1]. Since N>=N f(r), the bracket in (1) is at most f(r)(AB-N-sum_j t_j^2), bounded above by [AB-N-sum_j t_j^2]_+. Together with the count lower bound this proves (2), even in the overcomplete case. QED.

**Consequence B (arbitrary-count full joint transfer).** Under the hypotheses of Theorem A, the actual joint transfer has rank at least min(D(s),sum_j t_j(t_j-1)). If every receiver satisfies E>=t_j L-t_j(t_j-1), this is its exact rank by the quotient isomorphisms in Section 1. In the literal mixed system of d=1+#receivers third axes, M full owners with third vectors e_0 on the sender and e_j-lambda_i e_0 on receiver j, and R-M radial-only arms, the corank is exactly

    sum_j D(t_j) + [D(s)-sum_j t_j(t_j-1)]_+               (3)

in that equality regime, and at most (3) without the receiver saturation hypothesis. Indeed its dual tuples (F,H_j) project onto the joint transfer kernel on F in D_S with kernel direct sum_j D(T_j), since H_j-lambda_i F must belong to K_i. All terms refer to the SAME radial factors.

In particular, when E<=t_j L-t_j(t_j-1) for all receivers and sum_j t_j(t_j-1)>=D(s), the mixed system spans the whole space. This is a sufficient condition, not a general necessity when the receiver quotient is larger than its crossing projection. The count bound (1) is also valid beyond the half-width range and can substitute for (2) to prove stronger sufficient cases; it does not claim every incidence component dominates.

## 3. Multi-sender / multi-receiver directed routing consequence

Fix c0>=2 third axes and disjoint owner groups I_i of sizes s_i>=1 (<min(a,b)), with total M<=R. Partition any receiver group I_j into disjoint clusters (some labels may be unassigned); assign each cluster of size t to one source i!=j. Assume 2t<=min(a-s_i,b-s_i) for every assigned cluster. Let C_i be the sum of t(t-1) over clusters assigned to i. Then the original mixed system with these owners and R-M external third-only arms can attain corank at most

    sum_i [D(s_i)-C_i]_+.                                  (4)

Indeed for a label l in a cluster of group j assigned to i, take actual third vector e_j+epsilon lambda_l e_i (distinct lambda within the cluster). Unassigned labels remain e_j. For l,m in one cluster subtract the two actual tangent equations evaluated at x_l tensor y_m; after division by epsilon(lambda_l-lambda_m) one gets F_i(x_l,y_m)=0 at every nonzero epsilon. Append these normalized equations to the literal system. At epsilon=0 the base equations give each F_i in D_{I_i}; the appended equations give independent crossing systems on each F_i as evaluated in Section 2, with all clusters assigned to i disjoint from I_i and from one another. Their nonempty rank opens coexist on the original common radial space (projection to one sender quotient is dominant after normalizing its own vectors). Their total kernel dimension is exactly the right side of (4). A minor attaining that rank in the augmented matrix at zero stays nonzero for some finite nonzero epsilon. All appended equations are actual linear consequences at nonzero epsilon, so the rank bound holds for the literal tensor tangent. This permits directed cycles and arbitrarily many source groups using disjoint clusters in the same receiver. It does NOT show that arbitrary H3 admits such a routing; cross constraints between distinct clusters are not counted. Earlier collision-routing methods use closely related normalized equations; this consequence is stated with the present exact rectangle capacity and without a total-square bound, not as a priority claim.

## 4. Global H3 application: arbitrarily overowned stars, including d>a

Let n=ceil(abc/(L+c)), E=ab-n and suppose a,b>=2t+1 for some t>=2. For any d>=2 such that

    E<=tL-t(t-1),   E-L<=(d-1)t(t-1),                      (5)

one local block of width d with 1+(d-1)t owners has full mixed span at R=n, provided this count is <=n and E>=L. Indeed choose singleton sender and d-1 receiver groups of size t and use Consequence B. (E<=L is separately elementary.) If c can be partitioned into such d-width blocks with total owner counts <=n, all can coexist on the SAME n radial pairs: each nonzero local rank minor is a nonzero polynomial in the shared radial and block-supported third factors. Their product is nonzero. Unused labels can stay external and later be promoted. The full tensor tangent then has rank abc. A maximal minor is a polynomial of total degree <=2abc in the actual factors, hence nonzero somewhere on {0,...,2abc} in every coordinate by successive univariate root bounds. This fixes bounded integer factors before the arbitrary target tensor, exactly the official witness order. The usual parameter dimension lower bound gives equality of generic rank. The block count criterion does not cover all H3.

A particularly transparent general sector is E=tL-t(t-1), t|L, d=L/t divides c, min(a,b)>=2t+1. The local owner count m=1+(d-1)t=L-t+1 equals E/t, so the expected inequality cE<=nL implies (c/d)m<=n, even for rounded budgets. Conditions (5) hold with equality. No restriction m<=a or d<=a is required.

**Explicit unbounded perfect family.** Choose arbitrary t>=2 and u=t v-1 with integer v>=2. Put

    m=u(t(u-1)-1), a=tu, b=m-a+t+1,
    L=m+t-1, d=L/t, c=(u-2)L,
    n=t(u-2)m.

Then m congruent to 1 mod t, so d integer; ab=(a-t)m, E=tm=tL-t(t-1), and n(L+c)=abc. We have a>=3t, and b-a=tu(u-3)-u+t+1>=0 (for u=3 this is t-2>=0; for u>=4 it is positive). Also c>=m+t-1>b, and

    (a-1)(b-1)-c=(t-1)(u-1)(m-1)-1>0.

Thus these are strict H3 formats with min(a,b)>=2t+1. c/d=t(u-2) and n=m(c/d). Each of those blocks has exactly the proved local full star. Furthermore m/a=u-1-1/t>1, so ALL these local systems are beyond the M<=a assumption of the immediate predecessor. At unbounded u for fixed t, d/a grows without bound. Examples (a,b,c;n;local d,m)=(6,6,10;18;5,9), (10,28,108;210;18,35), (15,44,171;495;19,55). Another perfect example satisfying the sector is (9,21,70;135;14,27). This family illustrates a proof beyond the previous joint receiver gate; other historical approaches may already cover it. No claim of all-history novelty.

## 5. Verification and scope

check.py uses exact modular elimination at prime 1009. It constructs projected rectangle systems using literal radial vectors and also literal mixed tangent matrices with the prescribed third vectors, not independent entries. See verification.log. The first literal witness for (6,6,10)'s local block has corank 1; the second has corank 0. Both recorded; finite-field accidental rank loss does not refute the complex generic statement. These tests are regressions only. No finite certificate is a premise of Sections 1-4. The arbitrary-dimensional results do not remove all constraints on t_j, the sender-to-receiver joint maps with noncrossing surplus, or the global block/routing existence problem. In particular **full H3 remains unproved**. No exhaustive archive re-audit, Lean check, official submission or GitHub mutation.

References: Friedland, arXiv:0805.3777; Abo–Ottaviani–Peterson, arXiv:math/0607191; previous local `friedland_h3_joint_receivers_20261215/PROOF.md`; earlier `friedland_h3_rank_incidence_PROOF.md` (section 2) for the related graph evaluation bounds. Formal Conjectures' original theorem remains marked research open. Official residual URL: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2 (direct retrieval failed).
