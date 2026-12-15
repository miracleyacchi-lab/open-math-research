# RECT-H3: exact quiver local rank, one-relation overlap and primitive perfect closure

2026-12-15 JST. Partial paper proof, NOT unrestricted H3. Official target:
https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 .
This continues friedland_h3_weighted_flow_20261215.zip, explicitly reread in this turn. Earlier archived hierarchical-star and group-transfer search extracts were reviewed, including their parity and dimension obstructions; this is not an exhaustive historical audit. No priority claim. No Lean proof or GitHub/official submission.

## 1. Exact local rank via a quiver

Use the notation and genuine deformation of the preceding weighted-flow manuscript. For each coordinate row j in the B-axis, quotient out its own A directions (owners and probes) and Z directions (owners), leaving dimensions K=K_j, D=D_j. At that receiver every external source with n>0 owners sends e probes and optionally its full collision packet (chi=1; at most one destination per source). The local equations, in the quotient, are:
- all n owner diagonal evaluations F(x_l,z_l);
- every e probe evaluation on each of the n owner z_l;
- if chi=1, all n(n-1) crossed owner evaluations.

All quotient projections for these external sources can vary freely at this receiver. Actual own factors can be fixed independent, and projection patterns lifted. Let X be a quiver representation with central space of dimension D, and Y a representation of the same finite acyclic quiver with central space of dimension K (the dual of the first quotient). Build one inward branch per external source:

Full collision (or singleton source): one vertex i and arrow i -> 0. X_i has dimension n; its arrow columns are all z_l, generic. Y_i has dimension K-min(K,n+e) for collision, or K-min(K,1+e) for singleton without collision. The target arrow is an injection whose image is the annihilator of the span of the relevant first factors (owner and probe A vectors). These are generic subspaces.

Probe-only source with n>1: a branch vertex i -> 0, X_i dimension n, Y_i dimension max(0,K-e). Add n leaf vertices l, arrows l -> i. Each leaf has X_l dimension 1, Y_l dimension max(0,K-e-1). The source leaf arrows form a generic basis of X_i; the target leaf images are the hyperplanes in Y_i given by the n independent owner first factors (or zero space when needed). The branch arrow of X maps that basis to the actual z_l. The branch arrow of Y is an injection onto the annihilator of the probe A span. All leaf hyperplanes in it are independently generic, because the owner A factors are free independently conditional on probes. The case e=0 is also included, or may be simplified to n independent diagonal rank-one tests.

All target arrows are injective on a nonempty open, including zero-dimensional domains. All source arrow matrices are freely generic: the product of a general D x n matrix with a general invertible n x n matrix ranges over general D x n matrices, also when n>D. All target branch and leaf arrow matrices are freely generic up to choices of bases of their images. More explicitly, given generic target injections, choose first probe factors with span equal to the annihilator of the target branch image, then choose each owner first vector to induce the prescribed leaf hyperplane, or the required span for a collision. This realizes arbitrary generic injection-image data, including the cases e>=K or n+e>=K. Conversely generic tangent quotient factors give generic images of this type. Branches share only the central spaces and otherwise have disjoint factor parameters.

A quiver morphism X -> Y is uniquely determined by its central map F: C^D -> C^K, since target arrows are injective. It exists precisely when F sends every source image into its prescribed target annihilator: these are exactly the normalized local tangent conditions above. Thus the annihilator dimension is exactly the **generic** quiver Hom dimension, not a bound:

    local rank = KD - hom_Q(alpha,beta).                  (1)

Here alpha,beta are the integer dimension vectors just specified. No assumption that all incoming Z factors are independent is needed. This includes arbitrary probe-only branches with tied probe directions. The formula is exact for the normalized local architecture; it makes no claim about rank of additional higher-order terms of the unnormalized deformation.

For completeness, use Schofield's theorem over C (see source below). Define Euler form

    <alpha,beta> = sum_v alpha_v beta_v - sum_{arrows u->v} alpha_u beta_v.

The generic values satisfy

    hom(alpha,beta) = <alpha,beta> + ext(alpha,beta),
    ext(alpha,beta) = max_{gamma ->generic alpha} (-<gamma,beta>),
    gamma ->generic alpha    iff    ext(gamma,alpha-gamma)=0.          (2)

The notation gamma ->generic alpha means the general representation of dimension alpha admits a subrepresentation of dimension gamma. Thus exact local fullness is equivalent to

    <gamma,beta> >= <alpha,beta> for every gamma ->generic alpha.      (3)

In particular, for an exact local count with Euler form zero, the criterion is that every such Euler pairing is nonnegative. Equations (2) compute the answer by a finite recursion on sum(alpha): enumerate zero, alpha itself, and all proper coordinatewise subdimensional vectors; for proper gamma recursively decide ext(gamma,alpha-gamma). This is an exact mathematical algorithm for ALL packet parameters, even if it is exponentially costly. It is NOT a proof that every H3 budget admits routing. The supplied small recursion uses pruning by the necessary inequality <gamma,alpha-gamma>>=0 and can remove generic isolated diagonals (each such rank-one evaluation adds one condition up to the ambient dimension). This pruning preserves exactness.

If all rows pass (3), fix common generic A,Z factors using the finite intersection of their nonempty local rank opens on the same irreducible parameter space. The previous literal epsilon deformation gives genuine mixed span: append owner cross differences divided by eps^2 and probe/owner differences divided by eps, regular at zero, and use the nonzero full minor at zero to infer a genuine full span at nonzero eps. Thus (1)-(3) replace the previous sufficient weighted-cover/rank-stratum conditions by necessary and sufficient conditions for this normalized architecture.

Do not apply generic quiver Hom formulas to the entire Gale target arrangement as if its conormal spaces were independently generic. They share actual radial factors. Fixed-representation orbit-semigroup saturation is not automatic (Chindris 2009). In section 1 the simultaneous source/target genericity was proved specifically at each local receiver.

## 2. Elementary exact reflection for rectangular packets

For generic independently chosen subspaces U_i of C^K of dimension w_i, V_i of C^D of dimension n_i, write r(K,D;(w_i,n_i)) for dimension of sum_i U_i tensor V_i. Clamp widths/heights to ambient dims. Let N=sum n_i, C0=sum w_i n_i. If N<=D, rank=C0 by general independence of V_i. If N>D, set H=N-D. Use generic concatenated Z matrix Z: C^N -> C^D; its kernel is a general H-plane. Choose a general N x H matrix Gamma spanning that plane. A vector in the kernel of the packet sum map corresponds to T: C^H -> C^K with every column T gamma_il in U_i, where gamma_il are rows of Gamma. These constraints annihilate vectors in U_i^perp tensor span_l gamma_il. Those complementary A spaces are independently generic, and Gamma general gives independent generic Z block spans of dimensions min(n_i,H). Hence

    r(K,D;(w_i,n_i)) =
    C0 - K H + r(K,H;(K-w_i,min(n_i,H))).                 (4)

The analogous reflection interchanges the two factors. If H<D this strictly reduces one dimension. Full-width or full-height packets can alternatively be removed by quotienting their filled summand, projecting the remaining generic subspaces (dimension becomes min of old dimension and new ambient dimension). Generic singleton (1,1) packets can be removed and added afterwards by min(KD,r_rest+count). If all w_i=1, or all n_i=1, rank=min(KD,C0): allocate the dimension slots of the other factor cyclically among its coordinate vectors, then use generic full-spark vectors for the factor of line directions. These elementary operations give exact rank whenever recursion reaches base cases, otherwise return unknown. They are supplementary to the complete but more expensive quiver recursion.

For example K=6,D=3 with (w_i,n_i)=(1,1),(1,1),(2,2),(2,2),(4,2) has exact rank 18 by (4), but no weighted A-coordinate packing at exact capacity: every coordinate receiving height 2 must also receive one of the two height-1 slots to attain odd height 3, so at most two coordinates can be filled while six are required. The exact budget is 18. This is a strict local improvement, not a conjecture about generic rectangle ranks. The reflection algorithm and quiver formula both certify it.

## 3. One-relation overlap formula, including probe-only branches

A simpler exact formula works when the total owner count N among selected incoming sources equals D+1. For every owner label l write W_l for its A test space:
- full collision: W_l=span(all n owners' first vectors, e probes), common dimension min(K,n+e);
- probe-only: W_l=span(e probes, x_l), dimension min(K,e+1).
For generic Z factors the unique relation among the N columns z_l has all coefficients lambda_l nonzero. Thus the kernel of sum_l W_l tensor z_l is precisely tuples (lambda_l v)_l for v in intersection_l W_l. For each source i let s_i be the dimension of intersection of its W_l:
- collision: min(K,n+e);
- singleton: min(K,e+1);
- probe-only with n>=2: e if e<=K-2, and K if e>=K-1.
The last assertion follows by taking the quotient by the common probe span; in quotient dimension at least two, two independently generic lines intersect trivially, whereas in dimension at most one the W_l are all full. Independent generic source intersections intersect in dimension max(0,sum s_i-(m-1)K), where m is the number of selected incoming sources. Hence exact rank of these packets is

    sum_l dim W_l - max(0,sum_i s_i-(m-1)K).              (5)

Remaining owner diagonals from entirely unused sources are independent generic rank-one evaluations on the residual form space, and can fill it up to dimension. The formula treats genuine overlapping Z directions, not a disjoint-slot assumption.

## 4. Symbolic new range of uniform mixed seeds

Let integers m>=3, k>=2, G>=2, K=G k>=2m-2. Choose ANY integer S with

    (m-1)(K-1) < S <= (m-1)K-1.
    d=(m+1)k-1, a=K+S+1, b0=Gd-a+2, p=k b0,
    q=S+1-k, R0=b0(k+q).

Then M(a,b0,d;p,R0) holds at the exact integer dimension budget. The prior uniform cyclic method with disjoint incoming Z groups required S<=floor((d-k)/k)(K-1)=(m-1)(K-1); it does not apply to these specified seed profiles. Nor can the earlier weighted group covering be exact with all height-k groups when D=d-k=mk-1 is not divisible by k. Other historic architectures may still apply.

Proof: b0=mK-G-S+1>=K-G+2>=m+1 because k>=2, K>=2m-2. Place k owners and q exterior probes on each row. Choose e_1 in [0,K-k], e_2,...,e_m in [1,K-2] with sum q. This is possible because m-1<=q<=K-k+(m-1)(K-2): the lower bound follows from S>=(m-1)(K-1)+1>=2K-1 and k<=K/2, the upper bound follows from S<=(m-1)K-1 and K>=2m-2. In every row route full collision and e_1 probes to next cyclic row, and e_t probes to offset t, 2<=t<=m. At a receiver the quotient sizes are K and D=mk-1. There are exactly mk=D+1 active incoming owner vectors, k from each of m distinct rows (all other owner diagonals are kept separate). In formula (5) the common intersection dimensions sum to k+q=S+1<=(m-1)K, so there is no kernel among the active projected tests. Their number is k(k+q+m-1). The untouched diagonals from all other external rows number k(b0-m-1). Together this is k(S+b0-1)=k(mK-G)=K(mk-1)=KD. The local rank is full. The actual epsilon deformation then proves M. Finally dR0+p(a+b0-2)=a b0 d because a+b0-2=Gd and K=Gk. QED.

Illustrative seed (m,k,G,S)=(3,2,2,7): (a,b0,d,p,R0)=(12,4,7,8,32); all 3 incoming groups overlap with exactly one relation. Actual GF(1009), GF(1013) tangent matrices reach rank 336/336. The formula for arbitrary parameters above is a symbolic proof independent of these controls.

Optional application using the previously established two-arm growth theorem as a retained dependency (not reproved here): grow b0=4 to b=4+14t, t>=1, keep a=12,d=7,p=8. Then R=n=32+152t and c=7n/8=28+133t. The strict H3 inequalities hold, and n(a+b+c-2)=abc. Use n/8 mixed blocks to obtain full original H3. This is an illustrative consequence, not a claim of priority or necessary reliance on this architecture.

## 5. All primitive perfect budgets in the third-axis orientation

Let official H3 dimensions a<=b<c and L=a+b-2; n=ceil(abc/(L+c)), E=ab-n. A *perfect* budget means n L=c E, equivalently n(L+c)=abc. If Z is split into dimensions d_i, with p_i distinct owner labels assigned to each, every full mixed block at R=n obeys d_i E<=p_i L. If sum d_i=c and sum p_i<=n, equality is forced in each, with no owner labels left unused. In lowest terms n/c=P/D, every such block has p_i=s_i P and d_i=s_i D. In particular, if gcd(n,c)=1 the third-axis block method admits no proper splitting. This is an obstruction to that splitting method, not to H3.

But this entire primitive perfect sector is solvable by another orientation: gcd(n,c)=1 and nL=cE imply c divides L. In strict H3, c>b and L<=2b-2<2c, so necessarily c=L, and then n=ab/2, ab even. In fact we can directly prove H3 for ALL perfect formats with c=a+b-2 (even ab), not just primitive ones.

Proof: exchange the two radial axes if necessary so that the first dimension is a=2s even; the other radial dimension is b. Split the first axis into s two-dimensional blocks with exactly b owner labels per block. In a block, the other radial axes have dimensions c,b. Place one owner on each of the b coordinate rows, and q=s-1 exterior probes on every row, for R=b(1+q)=sb=n. The quotient width is K=c-1-q=b+s-2, retained dimension is D=2-1=1. Every row receives b-1 external owner diagonal tests, and send all q probes of every source to its next cyclic row. Projected Z directions are generically nonzero scalars in D=1, and the q probe A vectors and b-1 owner A vectors are independently generic in the receiver quotient. Their total b-1+q=K, so full local rank follows. There are no collisions. By the literal singleton epsilon deformation this gives M(c,b,2;b,n). The s block full-rank opens coexist on common radial factors, as in the preceding mixed assembly theorem; mark b owner labels in each block, and support the respective two-dimensional first factors there. All n labels contribute radial partial arms in each block. The original full tangent space is onto. This proof uses no Schofield theorem, earlier growth theorem or finite check. QED.

Thus the complete third-axis primitive perfect obstruction has been resolved. It does not solve all perfect formats: for (28,28,42) we have n=343, and n/gcd(n,a_i)=49>max(other two dimensions) for each possible retained axis. The singleton-per-row exact-block architecture cannot certify any exact partition in any orientation for that format. Multiowner methods or coupled deformations are necessary there; this example is not claimed to refute H3 or to be unknown to other prior methods. The remaining all-format problem is to obtain a valid routing or a different genuine deformation for arbitrary perfect and rounded budgets.

## 6. Official bounded integer grid and verification scope

A full genuine differential yields a nonzero abc-row minor of degree <=2abc in actual scalar factor coordinates. Repeated univariate root bounds give a witness on {0,...,2abc} for every coordinate, fixing the factors before the arbitrary complex tensor. This is the official H3 quantifier order. The proof applies to every format assembled above.

Tests: quiver.py checks 250 arbitrary small branch profiles against two prime-field genuine local rank matrices. It also identifies examples beyond the weighted covering condition, including a probe-only branch. seed_checks.py checks 9750 general seed parameter instances arithmetically and literal original tangents over two primes for the one-relation seed and two original H3 axis assemblies. Finite checks are supplementary and do not replace symbolic proofs. reflect.py is an elementary exact-when-resolved recursion, not a purported complete rank algorithm. quiver.py is exact in characteristic zero by Schofield's theorem; its naive recursion is not designed to scale to every large input.

Sources checked:
- Official H3, URL at top; public registered H1 proved / H2 open.
- A. Schofield, General Representations of Quivers, Proc. LMS (1992), DOI 10.1112/plms/s3-65.1.46, https://academic.oup.com/plms/article-abstract/s3-65/1/46/1508463 .
- W. Crawley-Boevey, Geometry of representations of algebras, general representation section giving explicit recursive equations, https://www.math.uni-bielefeld.de/~wcrawley/geomreps.pdf .
- Abo, Ottaviani, Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 .
- Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777 .
- C. Chindris, Orbit semigroups and the representation type of quivers, J. Pure Appl. Algebra (2009), https://www.sciencedirect.com/science/article/pii/S0022404908002831 .
No complete audit of all literature or archive; no Lean verification or official submission. The exact quiver local test is for the separated normalized packet architecture, not for arbitrary higher-order coupled constraints.
