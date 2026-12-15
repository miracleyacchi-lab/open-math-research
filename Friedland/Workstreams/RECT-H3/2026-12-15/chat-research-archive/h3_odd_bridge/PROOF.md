# Rectangular H3: an actual two-target odd bridge

2026-12-15 JST. Paper-level partial result, not a proof of unrestricted H3. Continues `h3_heterogeneous/PROOF.md` (directed graph lemma and heterogeneous packet routing); also relies on the lower-component-rank exclusion and common radial codimension lemma proved there and in `h3_one_axis_joint/PROOF.md`. The new ingredient is a two-target leading direction which consumes both directed crossings of a single donor pair, resolving two separate one-dimensional receiver residuals. The proof works over C and uses a separate normalized specialization of one radial label to prove a nonempty generic rank open. No independence of the two residual lines is assumed. A new infinite original perfect-budget family has odd local demands. No Lean check, upstream submission, GitHub write, or exhaustive prior-art audit.

## 1. Setup and retained results

For original strict H3 assume 4<=a<=b<c<(a-1)(b-1), L=a+b-2, n=ceil(abc/(L+c)), E=ab-n. More generally take R actual radial labels (x_l,y_l), put E=ab-R>=L, and allow fewer participating owners of third axes. Write W for the bilinear forms annihilating all R radial pairs. K_i is the subspace of W killing x_i times the entire second axis and the entire first axis times y_i. For a packet of width d, sender size s and receiver sizes t_j (1<=j<d), use M=s+sum t_j disjoint owner labels. For every receiver choose pairwise distinct fixed lambda_ji. Its local conormal tuples H=(F=H_0,H_1,...,H_(d-1)) satisfy H_j in W and F in K_i on the sender labels and H_j-lambda_ji F in K_i on receiver j. Add a directed graph of N distinct ordered crossings on U external labels, disjoint from the M owners, each imposing F(x_l,y_k)=0 (component-labelled version also permitted). The retained exact local count gives

    dim P = [dE-ML+s(s-1)-N]_+.

For d>=3 its conditions: d<=a, a>=s+2 max t_j, M+U<=min(b,R), R>=(d-1)(a+b-d), E<=t_j L-t_j(t_j-1) for every j, and s+max indegree<=a-1 for graph on F (component-labelled version uses size_j+indeg_j<=a-1). For d=2 use s+t_1<=a, R>=L, other conditions unchanged; for d=1 use s<=a with no receiver/radial gate. The absence of nonzero lower-component-rank tuples for the pure packet (no graph) is part of the retained proof, not an inference from its dimension count. It holds at every set of generic actual radial labels satisfying these pure-packet conditions.

Two elementary facts used in that proof:
* Normalizing marked second vectors to distinct coordinate vectors, first-arm tests in an unmarked column are x_i tensor ell_i for actual owner covectors ell_i. In a coefficient basis, if each last-nonzero pivot class has <=a labels, the tests are independent for full-spark x_i. After quotient by an own marked x_k the bound is a-1. In owner columns, own radial and second arm impose d+a-1 tests and the remaining first arms have loss only from parallel owner covectors. The sender class contributes s(s-1) ordered parallel pairs. Summed over columns, dimension after M owned radial/full constraints and ordinary U external marked radial labels plus graph tests is d(ab-M-U)-ML+s(s-1)-N.
* For generic R0 actual pairs, the rank-r projective locus in their common bilinear annihilator has dimension <=r(a+b-r)-R0-1 (fixed form, each independent pair costs one). If R0>=(d-1)(a+b-d), every d-dimensional component span V in that annihilator has rank-r stratum dimension <=r-1 for r<d. Hence the incidence of [form] and x in its left radical has dimension <=a-1. A freely variable actual radial pair annihilating every member of V costs at least d dimensions: if evaluation on x has rank e<d, the x stratum has dimension <=a-d+e because the radical incidence fiber has dimension d-e-1; evaluation on y then costs e. Rank e=d costs d directly. One imposes the intrinsic component-span rank bounds on the variable form tuples before counting radial-pair parameters; all solutions over the generic final data meet these bounds. This is the retained common radial lemma. For d=1 the cost is one for every nonzero F. For d=2 the gate is R0>=L.

## 2. Two-target clean bridge theorem

Take TWO disjoint owner packets P and Q of respective arbitrary widths, sender/receiver sizes and external directed graphs as in Section 1. Assume each exact local count leaves residual dimension ONE:
    dE-ML+s(s-1)-N=1
for its respective local profile. Their local graphs can share other radial labels. Choose alpha among the actual sender labels of P and beta among those of Q. Require beta not a vertex of P's graph and alpha not a vertex of Q's graph. Choose two distinct actual radial donor labels i,k outside both owner sets and both graphs. In addition to the local gates, impose on each packet
    s+3<=a,  t_j+2<=a (all receivers),
    M+U+3<=b, M+U+3<=R,
and the pure-packet lower-component-rank and common radial gates using R0=R-1 instead of R; explicitly for d>=2,
    E+1<=t_j L-t_j(t_j-1), R-1>=(d-1)(a+b-d).
The usual d=2 short-width condition and d>=3 size restrictions continue to apply. For d=1 omit the receiver and radial gate.

Then for the SAME generic R actual radial pairs the pair of scalar equations
    F_P(x_i,y_k)+F_Q(x_i,y_k)=0,
    F_P(x_k,y_i)+F_Q(x_k,y_i)=0
has zero kernel on the direct sum of the two local one-dimensional residual spaces. In particular one genuine donor unordered pair can fill one remaining dimension in EACH of two packets. The two rows are not independent freely chosen linear functionals: both are actual crossing evaluations of exactly the same pair.

### Proof by a normalized radial degeneration

Start with R-1 freely generic actual radial labels, all except i, and two independently generic vectors v in C^a and w in C^b. Set
    x_i=x_alpha+delta v,  y_i=y_beta+delta w.
For delta!=0 this is a dominant parameterization of all R actual pairs (indeed for fixed nonzero delta and other labels, v,w can realize any pair i). Denote the W of the R-1 retained pairs by W0. For every delta, work in W0^d, imposing the owner arms, old graph rows and one additional radial equation per component for label i.

In P the sender constraint F_P(x_alpha,-)=0 holds identically on the local space. Thus replace its additional radial F_P(x_i,y_i)=0 by the equivalent normalized equation
    F_P(v,y_beta+delta w)=0.
For Q the sender constraint F_Q(-,y_beta)=0 instead gives
    F_Q(x_alpha+delta v,w)=0.
For every H_j, j>=1, retain the ordinary additional radial equation H_j(x_i,y_i)=0. The normalized systems are polynomial in delta, and for nonzero delta have exactly the original local conormals. At zero, the extra equations for P are F_P(v,y_beta)=0 and H_j(x_alpha,y_beta)=0; for Q they are F_Q(x_alpha,w)=0 and H_j(x_alpha,y_beta)=0.

We prove (over generic retained data and v,w) that the normalized limiting system P is killed by the one additional test
    F_P(x_k,y_beta)=0.                                      (P-test)
and that Q is killed by
    F_Q(x_alpha,y_k)=0.                                     (Q-test)

Any nonzero solution of either augmented limiting system has full component span: forget all newly normalized equations and all graph rows, leaving the pure packet on the R-1 generic retained radial pairs, to which the retained lower-rank exclusion applies by the hypotheses. The d=1 case needs no lower-rank argument. Thus only full component rank d is counted below.

**Count for P.** Normalize the second vectors of its M own labels, U original marked graph labels, and beta,k to distinct coordinate vectors. All these labels are distinct, by the bridge clean conditions. Keep all retained first vectors and v full spark (no restriction on x_i, which is not among them). After own, marked radial and graph conditions, the dimension count is the retained column formula
    d(ab-M-U-2)-ML+s(s-1)-N.
In the extra beta column, the previous M owner first arms are accompanied by the d radial rows at x_beta, the d-1 rows H_j(x_alpha,y_beta), the F-row at v, and P-test at x_k. Before using pivot independence, view the whole set as x tensor coefficient covectors (u_0,...,u_(d-1)). Sender pivot class contains s+3 first vectors (its own s, x_beta, v, x_k); receiver pivot class j contains t_j+2 (its own t_j, x_beta, x_alpha). The lists within each class consist of distinct full-spark vectors. Thus the exact number of additional independent rows beyond M owner and d ordinary beta radial rows is d+1. No prior graph row enters this column. In the k column only its d ordinary radial tests and M first arms occur. Every other column is covered by the previous column formula. Now count the remaining R-1-(M+U+2) unmarked freely variable radial pairs on full-span solutions. The common radial lemma with R0=R-1 applies: all final solutions vanish on the R-1 independent generic actual pairs regardless of the special i. These remaining tests cost at least d dimensions each under the intrinsic rank-stratum restriction. The resulting generic projective fiber dimension is at most
    d(ab-M-U-2)-ML+s(s-1)-N-(d+1)
       -d(R-1-M-U-2)-1
    = dE-ML+s(s-1)-N-2
    = -1.
Consequently the augmented limiting P system is zero.

**Count for Q.** Normalize its M owner and U graph second vectors, y_alpha,y_k and w as distinct coordinate vectors (M+U+3<=b). The last vector w is just a free second direction, not an extra actual radial pair. The initial column formula (with only M+U+2 actual marked radial labels) is the same as for P. In the own beta sender column, after imposing its d radial and own F-column constraints, quotient by x_beta and u_0. The first-arm covectors of receiver j become its pivot u_j, all other sender covectors vanish; add a single H_j row at x_alpha in each receiver pivot, with t_j+1<=a-1. This gives d-1 extra rows exactly. In the w column, impose F_Q(x_alpha,w)=0, one extra independent sender-pivot test. In the k column impose Q-test, adding x_alpha in the sender pivot along with the d radial tests at x_k; s+2<=a, and the receiver pivots have t_j+1<=a. The alpha column has just its own d radial tests along with M first-arm tests. Thus the Q-specific extra conditions also cost d+1 exactly. Same number of independent retained unmarked radial labels and same projective count as for P, giving -1. This proves the augmented limiting Q system is zero.

These two generic rank conclusions hold simultaneously: the common parameter space of R-1 retained actual pairs and independent v,w is irreducible. All rank opens asserted above are nonempty there; second-direction normalizations are just valid coordinate changes on their nonempty opens, not incompatible constraints across packets. In each packet, the rank count on the nonzero delta system and its generic residual dimension one show that the limiting normalized system *before* its extra P-test or Q-test has dimension >=1 by upper semicontinuity. Adding the one test kills it, so it has dimension exactly one and the indicated test is nonzero on this line.

At delta=0, both original bridge rows tend respectively to
    F_Q(x_alpha,y_k),  F_P(x_k,y_beta)
on the two limiting local residuals, since F_P(x_alpha,-)=0 and F_Q(-,y_beta)=0. The two rows therefore kill the two-dimensional combined limiting kernel. The full-rank minor of the normalized combined system stays nonzero for generic delta!=0. The normalized radial rows used above are genuine equivalent conditions for nonzero delta. By dominance and polynomial rank openness, the claimed bridge is valid for generic actual R radial data. No assumption that independent local residual lines have independent crossing evaluation ratios was made. QED.

## 3. Heterogeneous routing with parity bridges

Use the retained heterogeneous construction of actual third factors. For all ordinary leading stars, the h-th sender label of size-s sender uses a perturbation epsilon^h e_(target,0), giving both directed crossings for every other label k>h. A *last star* h=s-1 has exactly one partner k=s and capacity TWO. It may instead be reserved for a parity bridge targeting distinct packets P,Q, both different from the donor packet. Choose the sender label h's third vector to be its previous base e_(donor,0) plus
    epsilon^(s-1) (e_(P,0)+e_(Q,0)).
Leave the last sender label on its base axis. Subtract actual first/second-arm rows at the two directed crossings and divide by epsilon^(s-1). They tend exactly to the two bridge equations in Section 2. Other stars in that donor packet retain their prescribed leading directions because their exponents are smaller. There is no double counting of actual directed pairs.

A sufficient full-rank routing criterion: after all ordinary stars, each packet has residual zero or one by the exact graph count, and all residual-one packets are partitioned into pairs with distinct reserved last stars whose clean conditions and strengthened local gates in Section 2 apply. The local rank opens and each bridge full-rank open hold simultaneously for the SAME generic R radial labels, by irreducibility, even when the different bridge proofs used different normalized degenerations. The augmented epsilon=0 conormal is zero. Its minor persists at nonzero epsilon, where all appended crossing equations are actual row consequences of the original tangent arms. This establishes the actual tangent span (and promotes unused radial labels if any). For original H3 a nonzero abc-row square minor degree <=2abc gives factors on the integer grid 0,...,2abc by the univariate root bound iterated over coordinates.

This removes the evenness restriction for such clean paired residuals. It does NOT assert all odd demands admit the required routing or clean donor.

## 4. Infinite exact-budget family with demand 15 (odd)

For every h=39+50v, integer v>=0, define
    a=(12h-23)/5, b=3h, L=(27h-33)/5,
    E=4L-15, d=(9h-26)/25,
    n=ab-E, c=L(h-3)/3.
All are integers; a<=b, L=15d+9. Also
    3ab=h(4L-15)=hE, n=E(h-3)/3,
so cE=nL and n(L+c)=abc. This is exactly the original H3 perfect budget (no rounding). For h>=39, c>b follows from L>5h, h-3>=36; c<ab-L-1=(a-1)(b-1) follows from E>=2L and c=abL/E-L. Strict H3 holds.

Use (h-3)/2 identical ten-packet units. Each consists of four SHORT packets of width d and six LONG of width d+1, all with sender size 3 and every receiver size 4. Width w has M=4w-1 owners and residual
    D(w)=wE-(4w-1)L+6=L-15w+6.
Thus D(d)=15 and D(d+1)=0. All ten-packet units combined have
    c=(h-3)(5d+3), n=(h-3)(20d+7)
axes and owners, which match the numbers above because L=15d+9 and E=60d+21. Name short packets A,B,C,D and long E,F,G,H,I,J (packet E is simply a label, not the bilinear dimension).

Each size-3 sender generates a four-condition first star and a two-condition final star. Use the following exact allocation:

    source   first star (4)   final star (2)
    A        C                C
    B        D                D
    C        A                A
    D        B                B
    E        C                bridge A+B
    F        A                bridge C+D
    G        A                C
    H        B                C
    I        B                D
    J        D                D

After ordinary stars, A,B,C,D each receives 14 and has one-dimensional residual, while all other packets have residual zero. In bridge E->A+B, neither of E's last two donor labels occurs in A or B's existing graph (E first star targets C); nor do A and B receive any stars from each other. The same holds for F->C+D (F first star targets A). Thus every clean condition is met. Each short target's old graph gets labels from at most 4 source packets, U<=12 (use U<=15). Max indegree <=2 since each donor group has 3 labels and groups are disjoint. All quantitative local gates follow: a>=89, a>=s+2*4=11, s+3<=a and t+2<=a; d+1<=a, d>=13; M_short+U+3<=4d+17<=b and M_long<=4d+3<=b since d<9h/25; n-1>=d(a+b-d-1), for n=ab-E>=6h^2 at h>=39 (expand n below), while d(a+b)<(9h/25)*(27h/5)=243h^2/125<2h^2. Direct expansion gives ab=(36h^2-69h)/5, E=(108h-207)/5, hence n=(36h^2-177h+207)/5, which indeed exceeds 6h^2 for h>=39 since 6h^2-177h+207>0 there. Also E+1=4L-14<=4L-12 is the strengthened receiver bound. The monotone radial gate holds for both widths. M+U+3<=n follows from n>b. Therefore by Section 3 H3 holds on the entire unbounded family, even though four packets in every unit have odd demands.

First member h=39: (a,b,c,n)=(89,117,2448,9612), L=204, E=801, d=13, eighteen ten-packet units. This is a proof of a symbolic family, not an assertion that unrelated earlier methods could not solve its formats.

## 5. Scope and sources

Sources reopened: official H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; Friedland https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson https://arxiv.org/abs/math/0607191 . Retained exact local graph count, lower-rank exclusion, common radial lemma, heterogeneous routing from the named local manuscripts. No all-history novelty claim or unrestricted H3 proof. Remaining actual obstacles include the marked second-direction and common radial dimension gates, unsaturated receiver kernels and the global existence of a clean integer routing (including a donor for each odd pair). The new theorem is not an assertion that arbitrary finite sets of odd residuals always have clean donors. The family proof is symbolic and finite-field tests only corroborate it.

## 6. Remove the extra one-unit receiver slack at the bridge

The bridge does not actually need E+1<=t_j L-t_j(t_j-1). Replace it by the original receiver gate
    E<=t_j L-t_j(t_j-1).
All other bridge conditions (notably the radial gate with R-1 and the marked-direction/size gates) remain. The full-component-rank column and projective counts in Section 2 are unchanged. Only the lower-rank exclusion on the normalized limiting systems needs care.

If a packet has a receiver then t_j>=2: otherwise t_j=1 implies E<=L, and E=L under the setup forces dE-ML+s(s-1)<=-(s-1)(L-s)<=0, contradicting its residual one. In particular E'=E+1<=t_j L for every receiver, even at the original boundary.

After dropping radial i, the R-1 generic pair space has dimension E'. Every t_j-owner annihilator has dimension [E'-t_j L+t_j(t_j-1)]_+<=1. The two retained labels alpha,beta are outside each receiver. On the quotient by the receiver t_j independent first and second directions, both dimensions are >=2 by t_j+2<=a<=b. The scalar test at the crossing (alpha,beta) is independent up to saturation from all scalar radial tests: on the quotient specialize its two freely variable external labels to distinct coordinate pairs, so their two radial diagonal products and the crossing are three independent products, then add the remaining freely generic radial products, each imposing one independent condition until the bilinear space vanishes. Therefore imposing H_j(x_alpha,y_beta)=0 annihilates any one-dimensional receiver kernel on the R-1 retained labels. This is an actual normalized limiting H_j radial test in BOTH packets. If F=0, all H_j are in their receiver annihilators; these tests force every H_j=0.

Next suppose F!=0 and some H_j=mu F (including mu=0). Distinct weights imply F annihilates both directions of the s sender labels and at least t_j-1 receiver labels. If s>=2 this annihilator is zero: imposing t_j+1 owner labels already gives untruncated dimension <=1-L+2t_j<0 since t_j+2<=a and L>=2a-2. If s=1, the t_j-owner annihilator has dimension at most one. In P, beta is outside this set of t_j labels. Its one-sided column annihilation condition F(-,y_beta)=0 cuts this space to zero on generic retained labels: quotient by the t_j full own spans and additionally y_beta, leaving (a-t_j)(b-t_j-1) matrix coordinates and R-1-t_j-1 freely generic scalar radial tests. Their dimension bound is
    [ (E'-t_j L+t_j(t_j-1)) -(a-t_j)+1 ]_+ =0.
The inequality uses E'-t_j L+t_j(t_j-1)<=1 and a-t_j>=2. Thus any surviving nonzero F has a nonzero linear functional F(-,y_beta). The independent v supplies the normalized test F(v,y_beta)=0, killing its one-dimensional space. In Q, the analogous additional annihilation of x_alpha reduces matrix dimension by b-t_j, and the generic independent w in F(x_alpha,w)=0 kills the corresponding line. All finite possible receiver choices and omitted labels can be handled simultaneously by intersections of nonempty opens.

Now every nonzero limiting solution has F!=0 and no H_j proportional to F. If q<d is the actual component span dimension, q>=2. Choose q-1 basis receivers and one extra dependent receiver. The lower-rank incidence count from the retained directed-graph manuscript (Section 2) can be applied to these projected components on the R-1 retained generic pairs, dropping graph and specializing tests after this exclusion. It bounds generic projective fiber dimension by
    qE'-mL+s(s-1)+2T+q-1
    <= -sL+s(s-1)+2T+q-1 <= -1
since m>=s+q min(t_j), E'<=min(t_j)L, T=max t_j and a>=s+2T, b>=a, q<=a-1. That count requires only the nonproportionality now proved, not the stronger receiver slack. For d=2, q<2 was already ruled out. For d=1, no nonzero lower ranks exist. Thus the limiting systems still have no nonzero lower-component-rank solutions, finishing the removal of the extra unit of slack. This argument uses the actual normalized special rows; it would be invalid simply to treat the R-1 receiver kernels as zero at the boundary.

## 7. Executed verification

`verification.log`: seven packet-pair profile checks (widths 1/1, 2/2, 3/3, 4/4, 2/3, plus two exact-boundary profiles) at three independently chosen finite-field parameter seeds and three delta values including zero (63 pair/parameter checks). In each, the two normalized local systems had exactly one-dimensional kernels; the two actual crossing rows had a nonzero determinant on those kernels; at delta=0 the off-diagonal evaluations were nonzero and diagonal evaluations zero. All passed. This includes the boundary where R-1 receiver annihilators have dimension one, not zero. The earlier literal three-axis test in verification.log was subsequently extended: `literal_verification.log` tests the literal nonzero-epsilon actual mixed tangent for target widths 1,2,3, twelve random data sets each, all full rank. Also checked the exact ten-packet star/bridge routing and 1000 arithmetic instances of the symbolic family. No finite check is used in the proof. The huge original first member is established by the symbolic packet proof and finite intersection of opens, not by a dense numeric rank computation of its original matrix.
