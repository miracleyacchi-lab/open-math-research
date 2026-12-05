# Dual second-order closure, projection dichotomy, and support-saturated alternating forms

Target Arxiv.0805.3777.isGenericRank_of_le_critical. Status M (paper necessary conditions and conditional structural theorems), C (executed exact arithmetic/finite-field consistency checks), Lean P, original O. Start ledger c00eb7a1a4c85baf2ef615d6c4136f2d36aebb5e. Read current ledger including the immediately prior dual-edge-overlap (73c9a0a50c65d21cceaf09df87a9d3489fc648bf), dual-short-circuit-minrank (8e9a10947ff571a2641a504604ccaa636aa8c349), joint-quadratic-Schur-parity and parallel strip-growth updates. Dependencies are the prior actual edge-span bound and primal/dual minrank lower bounds for the arithmetic corank cap, not for the second-order linear-algebra theorem. Sources: Friedland https://arxiv.org/abs/0805.3777 ; exact formal target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; bounded-rank normal form (Atkinson; contemporary account by Huang–Landsberg) https://doi.org/10.1007/s00029-026-01137-x ; Grassmann secants https://doi.org/10.1016/j.laa.2012.07.045 . No full historical re-audit or literature priority claim.

## 1. Actual dual matrix and mixed second derivatives

Work over C. Let V*=(A tensor B)/E, E=span of the r actual generic pairs x_i tensor y_i, dim V*=K=ab-r, T_i its projected pair tangent subspace, dim T_i=s=a+b-2. The sorted critical expected-rank hypotheses give h=r-c>=1 and Delta=rs-Kc>=0. General linear algebra below also holds for arbitrary fixed T_i in a common vector space with all nonzero z_i and any r,c. Define B=B_z: direct_sum T_i -> V* tensor C by sum v_i tensor z_i. At a generic maximum-rank point let R=ker B, Hspace=ker B^*, D=dim R=Delta+delta, delta=dim Hspace. R_i=pr_i R, U=sum R_i; P=sum_H im H (view H:C->V), W=P^ann. Let S be any linear right inverse on im B. First derivative at maximum rank implies D_i(w)R in im B for D_i(w)v=v_i tensor w; equivalently U tensor C is in im B and U subset W. This is the earlier orthogonality.

For arbitrary i,j and w,w', any v in R and H in Hspace satisfy
 H((D_j(w') S D_i(w)+D_i(w) S D_j(w'))v)=0.       (1)
Proof: put B into rank normal form using a complement of R and a complement of im B. All perturbations D have bottom kernel-to-cokernel block zero by maximal rank. Second order of the Schur complement is minus the kernel-to-image block times the image inverse times image-to-cokernel block, so polarization yields (1), including i=j with distinct directions. Changing S adds an element of R, killed by every first-order cokernel test, so (1) is independent of the choice. This is standard bounded-rank normal form applied to actual shared-coordinate perturbations, not a claim that arbitrary matrices D are independent.

## 2. Conditional closure and pair-independent case

Define K_ij=pr_i(ker(pr_j|R)) for i!=j. For any v_i in K_ij choose a lift v in R with v_j=0. Then (1) reduces to H(D_j(w') S(v_i tensor w))=0 for all H,w', and hence pr_j S(K_ij tensor C) subset T_j intersect W.
More generally if z is full spark and J consists of h labels not including i, put K_iJ=intersection_(j in J) K_ij. Then ALL components of S(K_iJ tensor C) belong to W. Indeed the quotient of B S(v_i tensor w)=v_i tensor w in (V*/W) tensor C is zero, and components at J vanish by the preceding conditional statement. Remaining r-h=c third factors independent, so every remaining quotient component vanishes. Thus the same closure holds for the sum of K_iJ over all such J, even without pair independence. No claim that this sum is R_i universally.

In particular if R->R_i direct_sum R_j is onto for every pair, K_ij=R_i. (Alternatively all components except i vanish directly, and z_i nonzero forces i.) Consequently
 S(U tensor C) subset direct_sum_i(T_i intersect W),
 F=B^(-1)(U tensor C) subset direct_sum_i(T_i intersect W).
The second assertion follows because R is contained in the right hand side. F is independent of S, dim F=D+c dim U. Let U_1=sum_i pr_i F; U subset U_1 subset W. At generic actual factors on this branch, mu_1=dim pr_i F is constant by label symmetry and rational rank charts; hence r mu_1>=D+c dim U. Apply the prior deterministic dual-edge-overlap lemma and its symmetric corollary L_new to the actual subspaces pr_i F (same generic-open conditions and label symmetry), yielding dim W>=dim U_1>=L_new(mu_1). No independent generic replacement of these subspaces.
If mu=dim R_i=1 and D>=2, pair independence follows automatically from generic label symmetry: otherwise all nonzero one-dimensional coordinate dual images in R^* coincide, forcing D=1.

## 3. Generic projection dichotomy and explicit corank bound

At generic actual factors, let f(k)=rank of R->direct_sum over a k-subset of labels of R_i. It depends only on k, is discretely concave by submodularity of sums of coordinate dual images, f(0)=0,f(1)=mu. By full spark f(h)=D: a relation vanishing on h labels has remaining support <=c and is zero. Thus mu>=ceil(D/h). For D>0, if pair independence fails and h>=2, f(2)<=2mu-1 and concavity gives D<=h(mu-1)+1. The same inequality holds for h=1 directly. Hence the dependent branch requires mu>=1+ceil((D-1)/h); the independent branch requires h>=2, 2mu<=D.

Use prior primal minrank t0 and dual minrank u0=kstar, and assume delta>0 (and denominators positive). Set
 p_min=t0-1+ceil(delta/(c-t0+1)),
 q_min=u0-1+ceil(D/(h-u0+1)),
 m=ceil(D/h),
 u_min=max(q_min,L_new(m)).
These give dim P>=p_min,dim U>=u_min. L_new is nondecreasing and defined by the prior edge/asymmetric span formula. In dependent branch put m_dep=1+ceil((D-1)/h); necessary m_dep<=s and
 p_min+max(q_min,L_new(m_dep))<=K.
In independent branch put m_1=ceil((c*u_min+D)/r); necessary h>=2,2m<=D,m_1<=s and
 p_min+max(u_min,L_new(m_1))<=K.
Also the previous inequality p_min+u_min<=K and previous caps delta<=c(K-s),delta<=hs-Delta hold. Thus either one of the two branch conditions must hold, a stronger arithmetic necessary test. For computing upper caps one may drop 2m<=D for a monotone relaxation, then search downward from that cap to the largest integer satisfying the exact necessary disjunction; this does not assume the exact disjunction is monotone. Zero caps from prior bounds remain zero; this is not a full all-format proof.

## 4. Saturated independent branch is a fixed destabilizing subspace

Suppose generically U=W and pair independence. Then F=direct_sum_i(T_i intersect U), by Section2 in one direction and the definition of B in the other. Consequently ell=dim(T_i intersect U), constant by generic symmetry, satisfies
 r ell=c dim U+D.
Furthermore fix generic x,y; vary z in the common generic open where these hypotheses hold. Local holomorphic sections of R have derivatives v' with B v'=-B'v in U tensor C, so v' in F and every component derivative in U. These sections' components span U with constant rank; the differential of U as a Grassmannian-valued map is zero. Hence U is constant as a function of z on a connected generic open (equivalently the rational map is constant in characteristic zero). If delta>0, 0<dim U<K, and
 r ell-(rs/K)dim U=Delta(1-dim U/K)+delta>0.
Therefore the saturated independent defect would force an actual pair arrangement subspace with ell/dim U>s/K, independent of generic third factors. Proving slope balance for all subspaces of the actual pair arrangement would exclude this branch, but such a theorem is not established. Neither U=W nor pair independence is asserted for all defects. No use of this structural consequence as a universal contradiction.

## 5. Support-saturated relations: alternating quotient without pair independence

For any nonzero v in R let U_v=span of v_i, u=dim U_v, I={i:v_i!=0}, n=|I|. With full spark, n>=c+u since the row code of the component matrix lies in the shortened scalar relation code on I, of dimension n-c. Call v support-saturated if n=c+u. Put Q=V*/W. For xi in U_v tensor C, consider q_j(xi)=pr_j S(xi) mod W in Q. This is independent of the choice of S. For j not in I, D_j(w')v=0; by (1) and linearity q_j vanishes identically. Also sum_j q_j(xi) tensor z_j=0. On I, the scalar row code of v equals the shortened relation code (same dimension u), so the Q-valued quotient relation factors uniquely as
 q_j(xi)=L_v(xi)(v_j)
 for a linear map L_v:U_v tensor C -> Hom(U_v,Q). In particular this factorization is valid simultaneously for all xi, not merely scalar output.
For H in Hspace define the bilinear form on U_v tensor C by
 omega_H(xi, v' tensor w')=H(w')(L_v(xi)(v')).
The evaluation is well-defined on Q because P annihilates W. By (1) on generators v_i tensor w, v_j tensor w', omega_H is alternating. Its radical contains M_v=span_i(v_i tensor z_i), since S(v_i tensor z_i) equals the single block v_i plus a member of R; hence L_v=0 there. It also contains U_v tensor ker H by definition and alternation.

Exact dim M_v=n-1: a relation sum_i alpha_i v_i tensor z_i=0 means the diagonal matrix of alpha preserves the scalar shortened relation code (the row span of v). On any c+1-subset J of I, the full-spark code restricted to support J is a one-dimensional line with all entries nonzero. Diagonal multiplication preserving that line forces alpha constant on J. Every two labels lie in such a subset, so all alpha equal; the all-ones dependence exists. Thus omega_H factors through a space of dimension (u-1)(c-1).

Stronger bound with t=rank H: project onto U_v tensor im H. The image of M_v has dimension >=u+t-1. Indeed H(z_i) for i in I span im H, so choose t-1 independent H(z_i); all H(z_i) outside their span include at least n-(c-1)=u+1 labels, by full spark of z. Choose u of these. The v_i on I are themselves full spark in U_v, since their row code is the shortened full-spark scalar code: restriction to any u coordinates is injective (a codeword zero there has support <=c) and hence onto. Modulo the chosen (t-1)-plane in im H, the u new tensors are independent; the first t-1 tensors are independent in that plane. This proves the lower bound, including t=1. For nonzero H,
 rank omega_H <= 2 floor((u-1)(t-1)/2).
If u=1 all these forms vanish for every H, so L_v=0 (the H(w) span P=Q^*) and S(U_v tensor C) has all components in W even when pair independence fails. More generally vanishing for all H is equivalent to L_v=0. If u0 is a proved minimum rank of nonzero relations and D>(h-u0)*mu (u0<=h), choose h-u0 labels and shorten R by imposing their components zero. A nonzero shortened relation exists by the dimension count; its rank is at most u0 by full spark and at least u0 by the minimum bound, hence it is support-saturated. This is a conditional existence result, not an assertion that these relations span R. In particular higher u,t can support nonzero alternating forms, as actual exception controls show. No universal cancellation.

## 6. Executed exact tests

Local code and logs: arithmetic scan of 8313 sorted critical formats a=5..18,b<=25,c<=min(60,(a-1)(b-1)); 88 boundary/no-nu skipped. Comparing exactly prior asymmetric edge cap with the new disjunction using same prior t0,u0, 7077/8225 strict improvements, 106 old zero caps, zero additional zero caps. Largest reduction 192 at (18,24,52):3398->3206. Examples (10,11,12)270->267,(100,100,100)244112->242816,(5,18,49)210->197. Not actual coranks or comparison with all other prior methods. No new solved formats.

GF10007/10009 exact NumPy elimination. Initial streamed container invocation unsupported, did not execute. Initial actual test with moment-curve Z failed first-order orthogonality at the sampled (5,5,3;r7) orientation; retained initial_verify.py/log. Revised verification uses general random normalized x,y,z for actual factors and explicit Vandermonde coordinate-compression controls. Final run completed 36 configs (28 actual,8 abstract coordinate-compression), 22 with nonzero cokernel (14 actual known exceptions,8 controls), 10 with pair independence and nonzero R (2 full-row-rank actual,8 controls), 8 defective pair-independent controls, 6 saturated pair-independent configs (2 actual full row rank,4 controls). Tested all mixed coordinate-direction/left-right-basis second-order equations across 5760 ordered label pairs, 5356 distinct-label conditional tests (2968 with nonzero conditional image), h-good intersection dimensions summed 698. All passed. The actual known exceptional cases had dependent projections; no claim of actual generic defective pair-independent critical witness. Tested appropriate complement full-spark ranks for h-good checks, not every possible subset in this run. Abstract controls have provable maximal rank by independent coordinate counts. Actual finite-field ranks do not certify characteristic-zero defectiveness.

Separate support audit: 22 attempted configs at two primes, one sampled (9,9,3;r13) at prime10009 not full spark, excluded before checking relations (no retry). Exhaustive third-factor full-spark test for the other 21 configs. 183 nonzero relation vectors, 151 support-saturated, 617 alternating forms (39 nonzero), all factorization, exact M_v dimension, radical, projected M_v rank and alternating rank bounds passed. Nonzero forms in swapped-axis known exception controls: (5,5,3) rank6, (7,7,3) rank12, (9,9,3) rank18 at tested forms. In sorted odd exception orientations these tested forms zero. Nonzero forms establish that universal second-order cancellation cannot be asserted from maximal-rank identities alone. No proof of a new defect or general full-rank claim.

SHA256:
audit.py 2eafe1501c0c44efa16823f5a69de336cc46442d44a064de65aab87595bf3eee
audit.log e0ce9b850da511de11dad61ab8f57c828f5bc501bd8e17fb17f0b32fbeb70512
verify.py 80fd887c5fd6befe1dba51314f914722f8a5f3f0c1ef26b31ab01f510262892b
verify.log 83bc3ba2135c2196063e000cfad17e9568edf2091c0848428fab40eb9f38743f
support.py aae0fb4b8696f38aaed73cfc4187d4d9c124eda4d5109fa1b5205c7e75bdbfd1
support.log e6b0f948d339065409ffdbd28618ce275b370605633dc22c6aab250033b5b6ca
initial_verify.py e426c91313b790d15fdb96621145873896ff10ee2f72f413dc3afad803bf71ff
initial_verify.log abcdfe375a33f903a1417eef1355d9d5afadb6ae0cd23caf4fdff80bcc904882
prior_audit.py fc2bb70b85e83095c7377da867251d8e020381491e89ae0b12de479f4f7890e7
edge_audit.py c3152a23a850e3bc9ddec4db3f5605a930fcc3c4b6427f03f7c6252a753b1185
prior_verify.py 75a600cea3b05410e5a3f3c31c90a21c86bddbe4e1e08a31049d1b0f4116b0f2

No local lean/lake present; no new Lean validation or official checker, no old-repository writes. Remaining: eliminate dependent projection profiles, obtain sufficient closure/slope balance in actual arrangements, or use support-saturated alternating forms and higher-order Schur identities to exclude full-rank conormal strata. Original O.
