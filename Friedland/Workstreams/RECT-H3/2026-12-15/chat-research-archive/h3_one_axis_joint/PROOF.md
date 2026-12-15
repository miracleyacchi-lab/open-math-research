# RECT-H3 — one-axis full joint transfer, and hybrid transfer without rectangle packing

2026-12-15 JST. Partial mathematical results, NOT unrestricted H3. Continue the immediate joint-receiver and overowned-rectangle manuscripts (both materialized and read), and the earlier full-receiver and uneven-pair hybrid proofs. Two independent extensions:
* Exact simultaneous FULL receiver quotient rank in a one-axis normalization regime, including M>a, arbitrary numbers and unequal sizes of receivers, and extra crossing rectangles. It gives a cyclic H3 assembly for a general rational occupancy criterion, including sender sizes s>1 in perfect budgets.
* Exact one-full-receiver plus many crossing rectangles without coordinate packing or a total owner count bound relative to a,b, under half-width or the explicit rank-stratum certificate. A concrete nonpackable example uses noncrossing capacity.

No exhaustive historical priority claim, Lean run, official submission or GitHub mutation. The official original H3 and original paper were reopened. These theorems retain explicit hypotheses; no assertion that all H3 triples satisfy them.

## 1. Actual conormal setup

Over C let 4<=a<=b, L=a+b-2, R<=ab-L. E=ab-R>=L. There are R freely generic actual radial pairs (x_i,y_i). Let W be their common bilinear annihilator and K_i={F in W: F(x_i,-)=F(-,y_i)=0}. Their dimensions are E and E-L. On a set S of s<=a distinct labels,
    D_S=intersection K_i over S, d(s)=dim D_S=[E-sL+s(s-1)]_+.
This follows by quotienting both independent spans and imposing the freely generic R-s scalar rank-one evaluations. In particular d(s) is nonincreasing. On receiver T of t labels put
    Q_T=(direct sum_(i in T) W/K_i)/(diagonal image W),
    Q(t)=dim Q_T=tL-E+d(t).
We use only genuine radial constraints throughout. Every local construction uses the same R radial arms; indices other than participating owners still impose all radial equations.

For a sender S and disjoint receivers T_j, j=1,...,J, with sizes s and t_j, choose distinct weights lambda_ji within each receiver. Put d=J+1, M=s+sum_j t_j, T=max_j t_j. Let U_l be additional disjoint subsets of labels, all outside S and receivers, of sizes u_l, U=sum u_l, N=sum u_l(u_l-1). These extra labels are external radial pairs in the local problem; optionally they belong to owners of another actual block. Consider on D_S the joint map
    F -> ([(lambda_ji F mod K_i)_(i in T_j)]_j,
          (F(x_i,y_k))_(i!=k in each U_l)).
Its kernel lifts to the space P of tuples (F,H_1,...,H_J) in W^d such that F in D_S, H_j-lambda_ji F in K_i for each receiver, and F vanishes on every selected crossing. The projection kernel F=0 is direct sum D_(T_j). Without extra crosses this is also the actual conormal at z=e_0 on S, z=e_j-lambda_ji e_0 on each T_j. All extra crossing equations in this note have an actual realization by row differences when connecting blocks.

## 2. Uniform one-axis full-rank theorem with extra crossings

**Theorem A.** Suppose
    d>=3, d<=a, s>=1, a>=s+2T,
    M+U<=min(b,R), s+max_l u_l<=a (if no additional sets, omit),
    R>=(d-1)(a+b-d),
    E<=t_j L-t_j(t_j-1) for every receiver j.             (A-gate)
Then
    dim P = [dE-ML+s(s-1)-N]_+,                          (1)
    rank joint = min(d(s), sum_j Q(t_j)+N).               (2)
No M<=a hypothesis. In this unsaturated-or-boundary receiver sector every d(t_j)=0. In particular Q(t_j) can greatly exceed t_j(t_j-1). The former wide crossing-only theorem does not by itself establish (1).

### 2.1. Elementary uniform pivot independence

Fix first vectors in full-spark position (any <=a of them independent). Let l_i be nonzero covectors in a q-dimensional coefficient space; in a chosen basis, assign each to the index of its last nonzero coordinate. If each such pivot class contains at most a labels, the products x_i tensor l_i are independent. Indeed project any relation onto its highest coordinate, use independence of the x_i of that class, and descend. After quotienting the first factor by a single marked x_k, the same statement holds with bound a-1 for all other x_i mod x_k. This holds simultaneously for EVERY covector system satisfying the pivot counts, even if selected adaptively. A zero covector imposes no test.

### 2.2. Shared radial codimension lemma

For general R radial pairs the projective rank-r locus in W has dimension <=r(a+b-r)-R-1, by incidence with the R freely varying pairs (one nontrivial hypersurface for each fixed nonzero form). Thus R>= (d-1)(a+b-d), d<=a, implies for every coefficient span of q<=d independent forms in W that its rank-r projective stratum has dimension <=r-1 for r<q, <=q-1 otherwise. The incidence of a nonzero projective form in that span and an x in its left radical has dimension <=a-1, by stratification on r. If evaluation at x has rank e<q, this incidence's projective fiber is of dimension q-e-1, hence the x stratum has dimension <=a-q+e; evaluation on y costs e independent linear conditions. If e=q it costs q directly. Therefore a freely variable radial pair annihilating all these forms costs at least q dimensions. To apply this in incidence with forms and radial factors varying jointly, first restrict the form spans by these intrinsic rank inequalities; every solution over the generic FINAL radial open satisfies them. The remaining radial factors can legitimately be counted conditional on such a span. This avoids substituting independent general linear tests for actual decomposable tests.

### 2.3. Column count on one normalized axis

Consider any selected set of marked labels of size m<=b, with a q-component tuple of bilinear forms whose value span is a q-plane. Normalize ONLY the second vectors of these m labels to distinct unit vectors (basis change in B). Leave the x_i genuinely generic, in particular full spark. Write l_i for the coefficient covector corresponding to the full owner; suppose all l_i nonzero. First-arm tests in each unmarked column are x_i tensor l_i. If these are independent their rank is m.

In marked column k, its own radial equations cost q at x_k; its own second-arm equations cost a-1 more (because the radial equation already imposes their value at x_k). The remaining first-arm tests act on the quotient by x_k and in the coefficient space dual quotient by l_k. The covectors proportional to l_k vanish in this quotient. If all other products are independent, the dimension of the marked column is
    (a-1)(q-1) - (m-size_of_parallel_class_of_l_k).
This yields total dimension
    q(ab-m)-mL+B_loss,                                   (3)
where B_loss counts ordered distinct parallel label pairs, by summing all columns. These counts use only within-column pivot independence, not independence of all m short-axis vectors. In the argument below this independence is UNIFORM for the indicated coefficient spans. All marked y-normalizations are on genuine nonempty opens. Thus dimension bounds in variable factors hold relative to their actual parameter dimension.

### 2.4. Full component rank q=d

For tuples (F,H_j) of full component rank d, use the coordinate covectors u_0,u_1,...,u_J. Sender labels have l_i=u_0, receiver j labels have l_i=u_j-lambda_ji u_0. Unmarked column products have pivot groups of sizes s,t_j. On quotient by a sender covector all receiver groups remain independent pivot groups. On quotient by a receiver covector, its own group except that label collapses to u_0 and joins the sender; the combined count is s+t_j-1<=a-1. All other pivot groups retain size <=a-1. Thus all required products in Section 2.3 independent by Section 2.1. The only nontrivial parallel class before quotient is the sender class, so B_loss=s(s-1).

Normalize also the U extra second vectors as separate coordinate columns (total M+U<=b). On an extra column k in group U_l, impose its own radial equations of rank d at x_k. The full-owner first arms now evaluatable in the quotient by x_k give the same pivot classes; add u_l-1 crossing tests with covector u_0 at other first vectors of this extra group. The combined pivot count for u_0 is s+u_l-1<=a-1; the others are unchanged. Hence the additional tests are independent and cost d+(u_l-1) on each such column, relative to the unmarked-column formula. No extra equations are imposed on other columns by the extra crossing sets. Consequently the initial linear space of d-tuples on marked and extra constraints has exact dimension
    d(ab-M-U)-ML+s(s-1)-N.
All other R-M-U free radial equations each cost at most d on this linear space, giving the elementary lower bound in (1), even without full-rank tuples. For the incidence stratum of full component rank d, each costs at least d by Section 2.2. Its projective generic fiber dimension is thus <=dE-ML+s(s-1)-N-1.

### 2.5. Exclusion of ALL lower-rank tuples by restricting to one dependent receiver

F=0 implies all H_j=0 because d(t_j)=0. Assume now F!=0 in a tuple of rank q<d. No H_j can be proportional to F, including zero: the relation H_j=lambda F makes F vanish on the s sender directions and at least t_j-1 receiver directions on each axis (weights distinct), so F in D_(s+t_j-1) and d(s+t_j-1)<=d(t_j)=0. Thus q>=2.

Pick q-1 receivers such that F and their H_j form a basis of the form span. Select ONE other receiver because q<d. We only study the projected tuple of q+1 components from these selected q receivers and the sender. It still has rank q; all omitted owners are treated as genuine scalar radial labels, and all extra crossing constraints may be DROPPED for this exclusion. This is the important improvement over counting the full Grassmannian Gr(q,d): the chosen projected tuple has parameter space Gr(q,q+1), dimension q, not q(d-q). There are finitely many possible selected subsets. Let m=s+sum of selected receiver sizes, so m<=M<=b, and m>=s+q t_min with t_min=min_j t_j.

Use basis u_0,u_1,...,u_(q-1) on the projected coefficient space from F and the basis receivers. The extra receiver has covectors w-lambda_i u_0 with w projecting nontrivially modulo u_0. Thus its last pivot is a basis receiver pivot j>=1. On an unmarked column, the only additional possible load is that pivot's own group plus this extra group, total <=2T<=a. For a marked column:
* Quotient by a sender covector: basis receiver covectors become basis directions; extra receiver covectors have a common last pivot in one of those groups. At most 2T<=a-1 labels on that pivot.
* Quotient by a basis receiver's covector: its remaining labels join sender at pivot 0, size s+t_j-1. Extra receiver can only add its size <=T to one pivot (possibly 0); zero covectors are discarded. All pivot classes <=s+2T-1<=a-1.
* Quotient by the extra receiver's covector: eliminate a basis receiver with a nonzero coefficient in w modulo u_0. The other extra receiver labels become multiples of u_0; the eliminated basis receiver can join pivot 0 or another basis pivot (or some of its covectors vanish). Again counts <=s+2T-1<=a-1.

Hence (3) applies uniformly to these projected tuples. The parallel pairs BEFORE quotient consist of sender pairs and possible parallel pairs between the extra and just one basis receiver (its direction modulo u_0 must be proportional). Since each group's weights distinct, there are at most T matches, i.e. B_loss<=s(s-1)+2T. The q-plane costs q parameters; the remaining R-m radial pairs cost q via Section 2.2. Therefore the generic projective incidence dimension is at most
    qE - m L + s(s-1)+2T+q-1
    <= -s L + s(s-1)+2T+q-1
    <= -1.
The first inequality uses E<=t_min L; the second uses a>=s+2T, b>=s+(d-1) and q<=d-1, so s(L-s+1)>=2T+d-1. Negative dimension excludes every such projected tuple over a common generic open, for every selected subset. This reasoning makes no assumption about independence of omitted actual owner labels from the form span.

Combining the upper and lower bounds proves (1). Projection onto F is injective because all d(t_j)=0. The dimension identity gives (2) if d(s)>0; if d(s)=0 the map domain is zero and P=0, which also agrees with (1) since the untruncated sender dimension and all receiver excesses are nonpositive. QED.

## 3. Cyclic assembly at arbitrary allowed rational occupancy

For original strict H3, 4<=a<=b<c<(a-1)(b-1), put
    n=ceil(abc/(L+c)), R=n, E=ab-n.
If E<=L, all K_i zero; n>=c and choose third factors spanning. Otherwise suppose integers t>=2, 1<=s<t, d>=3 satisfy
    d<=a, s+2t<=a, d divides c, c>=2d,
    M=s+(d-1)t, M+s<=b (M<=b suffices if s=1),
    n>=(d-1)(a+b-d),
    E<=tL-t(t-1),
    E/L <= M/d <= n/c.                                   (B-gate)
Then H3 holds for EVERY such parameter triple (rounded or perfect). The proof is not a finite-base induction.

Partition the third axes into c/d=B0 blocks and choose M actual owners for each block; their total count M B0<=n. In each block S has s owners with z=e_0, and d-1 receiver groups t owners each with z=e_j-lambda_i e_0. Theorem A at N=0 can leave s(s-1) residual dimensions even at perfect budget; do NOT ignore those. If s>=2, use the sender of the NEXT block as the only extra crossing group of size u=s for the current block. Because B0>=2 all these labels are disjoint locally, R>=M+s, and the extra group fits because our hypothesis a>=s+2t with s<t implies 2s<a, so yes. For s=1 no extra crossings needed. Modify each S_{j+1} third vector to e_(j+1,0)+eps mu_l e_(j,0), with distinct mu_l on that S. Then subtract actual first-/second-arm conditions at x_l tensor y_k for l!=k within S_{j+1}. Division by eps(mu_l-mu_k) gives the crossing evaluation F_j(x_l,y_k)=0 as an actual row consequence for eps!=0. Append these normalized rows. At eps=0 the original mixed problem decomposes into the packets, and the appended equations are exactly the extra local crosses, N=s(s-1). By (1) the local residual is [dE-ML]_+=0. All rank opens coexist on the SAME n actual radial pairs (finite nonempty polynomial opens on irreducible parameter space); no independent copies of W. Thus the augmented system has full rank at eps=0. Its minor remains nonzero for some eps!=0, where appended rows are literal row consequences. The original tangent matrix has full rank. Extra n-M B0 owners can be promoted from radial only to full without decreasing rank. This proves H3. A nonzero abc-row minor has degree <=2abc in actual factor coordinates; iterated univariate root bounds place all coordinates in {0,...,2abc} before choosing arbitrary target tensor, precisely the integer witness order of H3.

The occupancy certificate (B-gate) permits all ratios t-(t-s)/d meeting the listed conditions, including arbitrary s,t,d in that range. It does not assert they exhaust the density spectrum. At exact budget E/L=n/c no width can be rounded up without spending owners; these ratios are attained exactly.

### Examples and an explicit symbolic family with s>1

For (a,b,c)=(8,22,36), n=99, L=28, E=77; choose s=2,t=3,d=4, M=11; c/d=9. E/L=n/c=11/4. Each packet uses all three FULL receiver quotients Q=3L-E=7, while each has only 6 crossings. The sender has d(s)=23. Three full receivers remove 21, and the extra sender pair removes 2; exact full rank. Without the extra crossings this packet has corank 2. The short dimension a=8 is smaller than M=11 and M+s=13. The actual two-packet cyclic mixed system retaining all 99 radial labels was separately tested.

Also (5,49,88), n=154, E=91, L=52, s=1,t=2,d=4,M=7. Sender demand 39, three full receiver capacities 13 each, crossing-only supply 6. This is an unequally wide genuine multiple-full-quotient construction far outside the crossing-only equality regime.

For all t>=3 and w>=1 define
    s=t-1, d=t+1, a=3t-1, M=t^2+t-1,
    v=d*w+a-2, b=M*v, L=a+b-2,
    c=d*a*v-L, n=M*c/d.
Then M congruent -1 modulo d, so L divisible by d and n integer. E=ab-n=M L/d=(t-1/d)L, n(L+c)=abc, a<M. Strictness follows from b>=a and c-b=(d*a-2M)v-(a-2)=(t^2+1)v-(a-2)>0, while (a-1)(b-1)-c=a(M-d)v>0. L>=d*t(t-1) because v>=t, so E<=tL-t(t-1). a=s+2t, d<=a, b>=M+s, c>=2d. Finally
    n-(d-1)(a+b-d)
       >= (t-1)(b-5t) >=0,
by n=(2t-1+1/d)b-(t-1/d)(a-2), d-1=t and a-d=2t-2. All of (B-gate) holds. Thus the entire family is proved without a finite anchor. It is not a priority claim against all older H3 approaches. More generally the arithmetic script explores varying s,t,d with b=Mv and the congruence L mod d=0.

## 4. Independent supplement: one full receiver plus arbitrarily overowned extra crossing rectangles

**Theorem B.** In the setup of Section 1 with ONE receiver T of size t, all distinct weights, R>=L, E>=L, and extra rectangles of sizes u_l, assume
    2 max(t,max_l u_l)<=min(a-s,b-s),
    U=sum u_l<=(a-t)(b-t)-s,
    s+t+U<=R.
Then the exact joint map (one full Q_T and ALL extra ordered crossings) has rank
    min(d(s), Q(t)+N),      N=sum u_l(u_l-1).            (4)
There is no bound s+t+U<=a or <=b, and no packing condition on coordinate squares. The extra labels may greatly outnumber the long axis. This is complementary to Theorem A, which allows many full receivers.

Proof. Quotient F by both sender spans, dimensions A=a-s,B=b-s. In the lift (F,H) before remaining radial equations fix S,T to independent matched coordinates. As distinct weights prescribe H on receiver rows/columns consistently only if F vanishes on its entire t-square, the F variables available are AB-t^2; the H-only free variables number (a-t)(b-t)-s (sender diagonal constraints). The immediate preceding overowned-rectangles theorem, applied with N_radial=0 to the t-square and all extra u_l-squares, gives exact rectangle nullity
    [AB-t^2-sum u_l^2]_+
without a packing hypothesis. For completeness: fixed rank r forms have dimension r(A+B-r); the fixed-rank codimension of one w-square is >=w^2-floor([2w-r]_+^2/4), which by 2w<=min(A,B) is >=w^2 r(A+B-r)/(AB). Independent group factor parameters sum these codimensions, giving the count bound by incidence; ordinary dimension count gives the reverse. Transitivity on the independent T vectors permits fixing its t-square, and on sender quotient permits simultaneous generic extras. If the total square area is >=AB, F=0 already, then (4) is immediate: t(t-1)+N>=AB-t-U>=d(s), and Q(t)>=t(t-1).

Otherwise all extra F evaluations (U diagonals plus N crossings) are independent on the allowable F-space. Separately the H-only free space receives U generic scalar rank-one evaluations (the extra diagonals); they are independent by U<= its dimension. These two nonempty opens occur on the SAME freely variable extra pairs, so intersect. Thus the exact dimension before remaining pairs is
    (a-s)(b-s)-t^2+(a-t)(b-t)-s-2U-N.
Impose all R-s-t-U remaining actual radial pairs, evaluating (F,H) simultaneously. At rank two of evaluation each costs two, giving final dimension 2E-(s+t)L+s(s-1)-N. If at some stage generic evaluation rank drops to one, the polynomial identities FH'-F'H=0 for every pair imply a common coprime polynomial ratio H/F, when F is not identically zero. In the bihomogeneous (1,1) ring UFD, write every pair (P0 Q,P1 Q) with P0,P1 coprime of common bidegree. Bidegree (1,1) gives <=1 dimension, killed by a remaining evaluation. Bidegree (1,0) or (0,1) entails two independent linear factors on one axis and a common linear factor on the other; a nonzero final pair would require all R actual labels in the union of a codimension-two subspace on one axis and a hyperplane on the other, impossible for full-spark factors since R>=a+b-2. Constant ratio H=lambda F kills all but at most one receiver direction on both axes, giving final dimension <=d(s+t-1)<=d(t). The F=0 stratum also has dimension d(t), and rank zero of evaluation implies the entire form space zero. The rank drop considered only occurs while a pair remains to impose; otherwise the exact rank-two computation already finishes. Generic direction opens hold on all R actual factors, simultaneously with previous rank opens. This is the rank-one pencil argument of the earlier full-receiver theorem, used after the new rectangle-rank step, not an independence assumption about F and H.

The F=0 family and elementary dimension count give lower bound max(d(t),2E-(s+t)L+s(s-1)-N); the preceding classification supplies precisely that upper bound. Projection onto F yields (4), treating d(s)=0 trivially. QED.

We can also replace the half-width assumption by the explicit sufficient arithmetic condition that the fixed-rank rectangle codimension bound of the preceding overowned-rectangles note certifies exact count rank for the t,u_l squares with no scalar pairs. All square widths must fit A,B individually; for each r use the sum of their sharpened codimension minima with j ranging max(0,w+r-A)<=j<=min(w,r,B-w), omit an infeasible rank. If the maximum residual bound is <=[AB-t^2-sum u_l^2]_+, exactly the same proof applies. This is a sufficient gate for arbitrary widths, not a claim that it succeeds always.

**Example beyond ANY disjoint coordinate packing**: a=b=11,R=44,s=1,t=5, seventeen extra 2-squares. A=B=10; total square area 25+68=93. No disjoint coordinate packing exists even using arbitrary nonconsecutive row and column subsets. In each of the five distinguished t-square rows, the remaining 5 cells can be covered only in pairs by any 2-square, leaving at least one uncovered. Likewise the five distinguished columns each leave at least one uncovered. These two sets of uncovered cells are disjoint (the distinguished square is occupied), giving at least 10 uncovered cells, whereas the total area would require only 7. Yet Theorem B applies: 2t=10, U=34<=(11-5)^2-1=35, s+t+U=40<=44. E=77,L=20. The sender demand D=57, Q=23 (three beyond its 20 crosses), N=34. Exact joint rank 57. Crossing-only rank at most 54. Thus both old packing and old crossing-only capacity genuinely fail for this particular architecture, while all of its actual joint transfer is certified.

## 5. Verification and remaining scope

check.py: 40 actual overowned (M>a) local quotient systems over GF(1009), including 16 uneven profiles and 20 with additional crossing sets, all agree with (1); two selected perfect packets; one literal finite-epsilon two-block cyclic mixed witness retaining all 99 radial labels; 6,999 arithmetic members of perfect families, of which 6,384 s>=2. hybrid_check.py: 80 actual no-packing single-full-plus-cross joint rank checks, including 52 with s+t+U>b, and the explicit nonpackable example above. Exact modular tests are corroboration, never proof premises. First check script includes a helper for literal original matrices not needed by the executed local regressions. No Lean verification.

Theorem A removes the short-axis total label limit in its stated regime; it does NOT remove the long-axis normalization requirement M+U<=b or the radial rank gate, nor cover arbitrary receivers with d(t_j)>0. Theorem B removes coordinate packing for one full receiver plus crosses, not for many unrestricted full receiver quotients. Global B-gate still requires a feasible packet ratio and width; in particular arbitrary reduced denominator of E/L need not fit d<=a. These are real remaining obstacles to unrestricted H3. The new finite family counts are not global proof coverage or novelty counts.

Sources checked: official original H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; Friedland https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson https://arxiv.org/abs/math/0607191. Local prior h3_full_receiver, h3_uneven_pair_hybrid and the two immediate predecessors joint_receivers and overowned_rectangles. No exhaustive audit of every previous research file.
