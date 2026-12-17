# Crystal components: real roots, symmetric monodromy, genus and gonality (2026-12-17 JST)

Status: partial mathematical proofs only; the original uniqueness conjecture remains open. No Lean/checker run, submission, priority claim, or exhaustive literature audit. Prior packet: ../2026-12-17-2adic-genus/PROOF.md, confirmed on main at fdcd3f50b68cd4d5cdbff3f5718359b8959a1438. Original question: Abrate et al., The Biharmonic Mean (2016), https://arxiv.org/abs/1601.03081. Exact targets: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3 and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2. Official status not independently refreshed in this turn.

## A. Real roots and critical values

Let t_0=0,t_1=1,t_(i+1)=(X-2)t_i-t_(i-1)+1, and F_i=X*t_i*(2*t_i-1), i>=2. The crystal values are P_i=2F_i-1 for parameters >=4 (plus the isolated 35). F_i has degree N=2i-1. For X=2+2*cos(theta), 0<theta<pi, the closed form is

 t_i(X)=(1-cos((i+1/2)*theta)/cos(theta/2))/(4-X).

For theta_k=2*k*pi/(2*i+1), k=1,...,i, write w=sqrt(X) in (0,2). At odd k, t_i=1/(w*(2-w))>=1; at even k, t_i=-1/(w*(2+w))<0. Each of the i-1 intervals between successive theta_k therefore contains at least one zero of each of t_i and 2*t_i-1. Both polynomials have degree i-1, so each interval contains exactly one of each, all simple, distinct, and in 0<X<4. Neither vanishes at X=0. Including the factor X, F_i has N distinct real roots in [0,4). Rolle's theorem implies that its N-1 stationary points are all real, simple, and strictly interlaced with its roots.

Between successive real roots of F_i there are i-1 negative intervals and i-1 positive intervals (the leading coefficient is positive, the degree is odd, and the first root is zero). Each contains exactly one stationary point. Each negative interval has endpoints with t_i=0 and t_i=1/2; indeed in every gap between theta_k and theta_(k+1) there is one such root of each, and F_i is negative between those two roots. Thus there is an interior point with t_i=1/4. Throughout this interval, F_i=2X*(t_i-1/4)^2-X/8 >= -X/8, with equality at that point. If two negative intervals are ordered from smaller to larger X, the later minimum is strictly smaller than the earlier one: the later interval has a point of equality at X greater than the right endpoint of the earlier interval. All negative critical values are distinct and in (-1/2,0).

Each bounded positive interval has one of two types: t_i<0 or t_i>1/2. On the whole of 0<X<4, the trigonometric formula gives -1/(w*(2+w)) <= t_i <= 1/(w*(2-w)). Therefore on the negative-t and positive-t types, respectively,

 F_i <= E_-(w)=(w^2+2w+2)/(2+w)^2,
 F_i <= E_+(w)=(w^2-2w+2)/(2-w)^2.

These follow since t*(2t-1) is strictly decreasing for t<0 and increasing for t>1/2. Both E_- and E_+ are strictly increasing for 0<w<2: their derivatives are 2w/(2+w)^3 and 2w/(2-w)^3. Every bounded positive interval contains an extremum sample theta_k with k in {2,...,i}: the two roots in each gap separate consecutive positive regions, theta_1 lies in the unbounded rightmost positive region, and the final positive region terminates at X=0. At such a sample the applicable envelope is attained. Comparing a point of envelope equality in a later interval to the envelope at the right endpoint of an earlier interval proves that positive maxima of the same type are strictly increasing in X. Hence a positive critical value can occur at most twice (at most once per type). Negative values occur exactly once if present, and zero is not a critical value.

## B. Absolute indecomposability and monodromy

F_i is indecomposable over C. If F_i=G(H) with deg(G),deg(H)>1 then both degrees are odd, at least 3. Choose a root b of G'. Every root a of H-b is a critical point of F_i with value G(b). If a root has multiplicity e>=2, and b has multiplicity k>=1 as root of G', then F_i' has multiplicity e*k+e-1>=3 at a, contradiction. Thus all deg(H)>=3 roots of H-b are distinct critical points having the same value, contradicting A. This strengthens the Q-indecomposability of the earlier packet.

The geometric monodromy group of F_i(X)-Z is S_N. By Luroth and the unique pole at infinity of a polynomial, indecomposability is equivalent to primitivity of the monodromy action (see Lemma 3.2 of https://pmc.ncbi.nlm.nih.gov/articles/PMC6314277/). A negative critical value has just one simple ramification point, so its local monodromy is a single transposition. A primitive permutation group containing a transposition is the full symmetric group: the graph whose edges are the conjugates of that transposition has connected components forming an invariant block system. It has an edge, hence is connected by primitivity. Edge transpositions of a connected graph generate the full symmetric group.

## C. Explicit genus formula and stronger universal bound

Let 2<=i<j, N=2i-1,M=2j-1,d=gcd(N,M). Let C_ij be the smooth projective normalization of F_i(X)=F_j(Y). Its geometric integrality is proved in the preceding 2-adic-genus packet. Define S to be the number of pairs (a,b) of critical points F_i'(a)=F_j'(b)=0 with F_i(a)=F_j(b). Every affine singularity is such a pair and is an ordinary node: the leading quadratic part is a nondegenerate difference of squares with nonzero coefficients because the critical points are simple. The separated-variable genus formula is

 g(C_ij)=((N-1)*(M-1)-(d-1))/2 - S.

Proof by projection to X (degree M): for each critical b of F_j, the N roots with multiplicity of F_i(X)=F_j(b) include each common critical a with multiplicity two. Each regular preimage contributes one simple ramification point. At a node there are two branches unramified over X, as the quadratic tangent lines both have nonzero X direction. Thus finite ramification contribution is N*(M-1)-2*S. At infinity there are d branches of ramification index M/d, contribution M-d: substitute X=u^(-M/d), Y=u^(-N/d)*v and use the M simple roots of the leading equation in v, grouped into orbits of size M/d under u -> zeta*u. Riemann-Hurwitz gives the formula. Related standard formula: https://www.isibang.ac.in/~sury/fxgy.pdf ; also Ding and Zieve, The relative Riemann-Hurwitz formula, https://doi.org/10.1080/00927872.2021.1968886.

By A, each of the i-1 negative critical points of F_i can match at most one of F_j, and each of its i-1 positive critical points can match at most two. Therefore S<=3*(i-1), and for every pair

 g(C_ij) >= 2*(i-1)*(j-1)-3*(i-1)-(d-1)/2.

This holds also for coprime degrees and can be combined by taking the maximum with the earlier 2-adic genus bound (which guarantees g>=2). Growing genus does not alone rule out an individual positive integer point.

## D. Primitive projections and gonality

Let z=F_i(X)=F_j(Y). Let E_i,E_j be the two splitting fields of F_i(T)-z,F_j(T)-z over C(z). Their Galois groups are S_N,S_M by B. Their intersection is Galois, so its group is a common quotient of S_N and S_M. Since M>N>=3 and M>=5, the only possible common quotients of the two symmetric groups are trivial or C_2 (the normal subgroups of S_M for M>=5 are 1,A_M,S_M and S_M is too large to be a quotient of S_N). The subfield C(Y) of E_j has degree M odd over C(z); its intersection with E_i therefore has degree dividing both 2 and M, hence is C(z). As E_i is Galois, the Galois group of E_i*C(Y) over C(Y) is S_N by restriction. Thus the monodromy of the projection C_ij -> P^1_Y is S_N in its natural primitive action; in particular the function field extension C(X,Y)/C(Y) has no proper intermediate field. Likewise the projection to X is primitive, by interchanging i,j.

Let gamma be the geometric gonality, the smallest degree of a nonconstant map to P^1 over C. The Y projection gives gamma<=N. If gamma<N, a function zeta of degree gamma cannot belong to C(Y), so by primitivity C(Y,zeta)=C(X,Y). The Castelnuovo-Severi inequality for the two rational subfields now yields g(C_ij)<=(N-1)*(gamma-1). Reference: Theorem 2.2 of https://pi.math.cornell.edu/~zywina/papers/lowgonality.pdf . Consequently

 gamma >= min(N, 1+ceil(g(C_ij)/(N-1))) >= min(2*i-1, j-1).

For the last inequality use C: g/(N-1) >= j-5/2-(d-1)/(2*(N-1)). If d<N, this is strictly greater than j-3. If d=N then M is an odd multiple >=3 of N, so j>=3*i-1 and the bound j-3>=N-1 suffices. In particular the gonality is exactly 2*i-1 whenever j>=2*i. This is a structural result, not an integer-point exclusion.

## E. Exact finite diagnostics

verify.py uses SymPy exact polynomial arithmetic. For i=2..17, it computes the primitive resultant R_i(z)=Res_X(F_i(X)-z,F_i'(X)). Each has degree 2i-2, is squarefree, and the derivative has 2i-2 distinct real roots (exact root counts). For all 120 pairs, gcd(R_i,R_j)=1, so S=0 and the genus equals the formula in C with S=0 for those pairs. The script reports the checked counts and no failure. Finite checks are not a proof that S=0 at arbitrary indices. No claim is made that the critical polynomials are irreducible for all indices. No Lean check or absolute bound on p,q,i,j; neither high gonality nor finiteness implies the absence of integer points. The main remaining task is a genuine global arithmetic exclusion, not another reformulation of fixed-index finiteness.
