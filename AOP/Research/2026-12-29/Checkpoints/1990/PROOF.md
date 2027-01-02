# Simultaneous actual binary multi-slab row-difference quotient and persistent physical derivatives
2027-01-02 JST. New shared specialization for multiple slabs and common-hub transfer (not separate donor/target specialization). Conditional rank interface; does NOT prove arbitrary-even-min lower yet. No finite tensor ranks. Exact same-label mechanism, useful for joint transfer constructions beyond pairwise nonempty opens.

## 1. Physical data in one common labeled original product

Let M>=2, n>=3, actual tensor factors A=C^n,B=C^(n+d),Z=direct sum M physical binary slabs Z_T splitting one actual width2M factor. For each T=1,...,M assign n foundational ordinary owners plus t_T extra ordinary owners. Suppose D=d-2(M-1)>=0, 0<=t_T<=D, and total extras <= n(d-M+1). (These are sufficient common radial/row capacity guards; later geometric proof may use stricter bounds.) Choose fixed distinct complex alpha_T. In common physical bases e_i,f_i (i cyclic mod n), complementary F=C^d in B, choose all actual g_i^T∈F generically. Put all foundational core marks SIMULTANEOUSLY
  a_i^T=e_i+epsilon alpha_T e_(i+1),
  b_i^T=f_i+g_i^T,
last binary marks x_i^T=(1,lambda_i^T), distinct within T.
Let A_T be matrix with columns a_i^T and P cyclic shift; A_T=I+epsilon alpha_T P invertible for epsilon near0. For each extra p of T choose actual a_p^{T,*}=SUM_j d_j^{T,p} a_j^T, actual b_p^{T,*}∈F (can assume them independent inside slab), actual binary mark y_p^{T,*}=(1,nu_p^T) distinct from foundational x_i^T and other extras. All these are literal core pure/last vector labels. No neutral products with target-specific incompatible choices.

Common S span of ALL original pure core radials has independence nonempty open even at epsilon=0: for each row i, M vectors f_i+g_i^T generically independent (d>=2(M-1)>=M-1), pure base span dimension Mn. Its intersection with A⊗F is direct sum e_i⊗U_i, where U_i=span_{p!=T}(g_i^p-g_i^T), independent of basepoint T, dimension M-1. Therefore quotient of A⊗F by this intersection dimension n(d-M+1). The extra labels a_p^{T,*}⊗b_p^{T,*} arbitrary pure in A⊗F at epsilon0 (A_T=I) and actual pure tensors span that whole A⊗F. Successively choose independent extra classes within this quotient up to stated capacity. This proves nonempty radial independence open on actual core data; can separately require each slab b_p^T independent and a_p^T nonzero, etc. Intersect all later nonempty generic opens. For small epsilon actual S remains independent; regardless of any last-factor motions with core fixed, S⊗Z remains literal radial space (one actual ordinary owner contributes its core pure times entire Z).

## 2. Actual simultaneous target row quotient

For any target slab T, use its OWN ACTUAL basis a_i^T of A and b_i^T of the first n B directions, with common complement F. n foundational own binary ordinary tangents fill every b_i^T-column cell: diagonal its full own radial Z_T, offdiag two distinct own binary lines span Z_T. Free scalar row r is psi_r^T(z) F where psi_r^T(z)=z_1-lambda_r^T z_0. In this adapted basis, opposite foundational label (p,i), p!=T, decomposes its A factor by actual coefficient matrix
  A_T^{-1} A_p = I + epsilon(alpha_p-alpha_T)P+O(epsilon²),
its B factor equals b_i^T + (g_i^p-g_i^T). Thus its literal full Z_T radial auxiliary projection into row r after foundational target own tangents is
   (A_T^{-1}A_p)_{ri} psi_r^T(z)(g_i^p-g_i^T).
Choose two actual independent z per label: z=(0,1) and z=x_i^T. First column tends row i times difference (psi_i=1), others zero. Second column has row i identically zero and after division by nonzero epsilon tends only row i+1 times difference with coefficient
  (alpha_p-alpha_T)(lambda_i^T-lambda_(i+1)^T) !=0.
All other rows O(epsilon) after scaling. This is a finite true column operation (nonzero scaling), NOT claim at epsilon0 raw rank.

At common epsilon-limit, all (M-1)n opposite foundational aux labels give exactly in each row r the subspace U_r+U_(r-1), independently if dimension 2(M-1). Importantly U_i is the same difference span for EVERY target T, though chosen spanning difference lists use different basepoint T. Generic common actual g make these sums dimension 2(M-1): for any fixed adjacent index pair their difference vectors of two independent sets can be prescribed arbitrary bases with independent union, so nonempty open at fixed r; intersect across finitely many r. No requirement simultaneously prescribed distinct bases, only actual maximal rank open. All such row aux column scalings give a common chart at small epsilon with independent pivots whose quotient projection is regular and tends to row quotient by U_r+U_(r-1). Need actual quotient basis? Pick any fixed complementary coordinates to scaled-limit pivot span, then at nearby epsilon the same minor stays nonzero and Schur projection recovers limiting quotient regularly. Works independently for each target since there are finitely many, actual original data common.

Target own extras A-arms plus corresponding radial give x_p^{T,*}⊗A⊗b_p^{T,*}; choose full A actual basis so row residual contribution is its b_p^{T,*} direction multiplied by psi_r^T(y_p^{T,*}) nonzero. Thus simultaneously each target kills actual B_T=span_p b_p^{T,*} independently rowwise, generic mod U_r+U_(r-1) since dim t_T<=D. This is yet another finite maximal rank nonempty open on SAME actual label variables: at fixed T,r, choose generic independent extra B outside difference union, then all finite such opens intersect. Consequently after foundational own tangents, all opposite foundational radial aux and all target extra A-arms+radials, actual quotient has regular limit
 W^T = direct sum over r of W_r^T=F/(U_r+U_(r-1)+B_T), dimension D-t_T each row.
All these quotient charts realized at SAME small nonzero epsilon and SAME common original core labels; not concatenated independently specialized radial spans. Only some of actual target tangent/aux columns used. Other target extra B-arms and all other-slab extra radial aux still to add.

## 3. Exact remaining physical column limits

For opposite extra label p,q (p≠T), its full Z_T aux gives row value
 (A_T^{-1} A_p d^{p,q})_r psi_r^T(z) [b_q^{p,*}] in W_r^T.
At epsilon limit equals d_r^{p,q} psi_r^T(z) [b_q^{p,*}], with SAME actual d defined in its owner slab. This is two true columns z=(1,0),(0,1). Target extra q B-arm along actual F gives row value
 d_r^{T,q} psi_r^T(y_q^{T,*}) [b] in W_r^T, b∈F;
directions in b_i^T and B_T already killed. These limits regular on simultaneous pivot charts. No arbitrary ability to prescribe rows independently unless actual a_q support permits it.

## 4. True persistent source kernel relations and ALL destination derivatives on common labels

Within each source slab p, foundational a_i^p actual basis and foundational b_i^p independent modulo extra b_q^{p,*}. Source extra q B-arm (along b_i^p) lies modulo radial in span of own foundational tangents by rowwise decomposition of y_q^{p,*} in binary x_j^p,x_i^p for j!=i:
 coefficients A=(lambda_i^p-nu_q^p)/(lambda_i^p-lambda_j^p), B=1-A,
 expansion a_q^{p,*}=SUM d_j^{p,q} a_j^p. Diagonal radial is in common S⊗Z. This gives persistent relation K_(p;q,i). Extra-extra relations H_(p;q,v) for q≠v analogous decomposition of y_q^p in x_j^p,y_v^p when B-direction b_v^{p,*}; q=v use radial (0,1) decomposition. Exact source formulas as in general width4 lower proof; these are true relations regardless of other slabs' pure radial aux or actual specialized initial ranks. On open independent b extras/d nonzero, foundational K plus extra H independent t_p(n+t_p) by distinctive extra owner B-arms and diagonal A-arm terms; if CP0883 actual generic K size equals this can use as basis, but this interface does not assume it.

For every source p and destination T≠p, choose physical velocities of base source i in real Z_T direction (0,1) with independently variable scalar w_i^{p,T}, and keep all extra source marks stationary. Can sum these velocity directions for same actual owner across different slabs because they are literal independent component entries of width2M vector, not separate fictitious owner copies. All core fixed, common S⊗Z fixed. Project derivative on K_(p;q,i) into target regular row chart. Source a_j^p in target basis as above tends e_j, source b_i^p free difference g_i^p-g_i^T; psi_r^T((0,1))=1. Thus row r limit
  d_r^{p,q} [g_i^p-g_i^T] * [ w_i^{p,T} + (lambda_i^p-nu_q^p)(w_r^{p,T}-w_i^{p,T})/(lambda_i^p-lambda_r^p)]
for i!=r,r-1, zero for i=r,r-1 because U_r/Uprev kill that difference. At finite epsilon regular formula sums actual d_j(A_T^-1 A_p)_{rj} times binary coefficients and physical rates, so same limit true. Last marks lambda_i^p in these source poles are SAME variables as that slab's own binary x_i^p wherever it is target; no independent new lambda labels for other direction.
For additional H_(p;q,v), choose signs; derivative limit row
  d_r^{p,q} w_r^{p,T} [b_v^{p,*}] c_{q,v}^p/(lambda_r^p-nu_v^p),
where c=nu_q^p-nu_v^p when q!=v and c=1 when q=v. Extras stationary, only old base B-arm terms; radial corrections in common S⊗Z fixed. Valid simultaneously all source/destinations.

## 5. Actual rank interface and limitation
These common finite-dimensional row-limit formulas are on ONE actual original label product (epsilon common, alpha_T distinct). Nonzero minors in combined quotient-column matrix, including remaining aux/extra B-arms and derivatives on persistent actual source relations, can be transferred to finite small epsilon by simultaneously regular pivot charts as above. Further normalizations of pole parameters must respect same actual lambda_i^T shared when each slab is both source and target and same owner velocity components. In particular cannot infer arbitrary generic hub stack from pairwise rank alone. If one constructs full independence/surjectivity of genuine combined derivative after all actual remaining quotient columns and knows true initial generic kernel/cokernel ranks, actual global Schur lift follows. This source supplies geometric/common data mechanism only. No claimed lower-hub completion, no general AOP proof. Independent mathematical review welcome.
