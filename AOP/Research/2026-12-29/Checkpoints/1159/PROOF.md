# Actual projective-frame h+1 ordinary owners, every width and every pair of free core strips

2027-01-01 JST. Symbolic extension of all-width head theorem. For every h>=2, every M,N>=h+1, exactly t=h+1 ordinary tangents plus any u>=0 genuine first-axis auxiliary radial fibers, actual generic expected rank (no exceptions in this scope). No divisibility assumption; all physical product constraints maintained. No finite tensor seeds. Independent mathematical audit requested. No complete AOP or Lean claim.

## 1. Exact statement and previous dependency

Write n=h+1, L=M+N-2, P=MN-n for off-diagonal (including every free-strip) scalar coordinates. The local actual generic affine rank in format (h,M,N) with counts (t=n; u,0,0) is
   min(h MN, n(h+L)+h u).

Dependency: all-width head-only source /tmp/aop-projective-frame-all-width-product-vandermonde-20270101.eVBNex/PROOF.md SHA256 d929fcdc9bcc68688a75f977d0840bc6b1819dac2b5b73cb3c59372c0e357555, §2-3. In that source, for EVERY h>=2, n=h+1, the 2n polynomials F_i and X F_i (owner incident-edge product roots) are independent at a specialization of owner parameters alpha_i=beta_i=lambda_i, all nonzero and mutually distinct. For odd n use nth roots; for even n use m=n-1 odd roots plus one generic T, with nonzero two-by-two formal principal-part determinant. This base also has all F_i(0) nonzero. Those specializations need not have distinct off-diagonal products; only their explicit coefficient determinant is evaluated there. The actual product-root distinct open is used at the END of the current proof. Base is a symbolic proven construction, no finite scan.

## 2. A general polynomial extension lemma

Let n=h+1, h>=1; fix pairwise distinct, nonzero lambda_i (i=1,...,n). Let F_i(X) be monic degree h f polynomials, all F_i(0)!=0, with f>=1. Assume
   sum_i F_i C[X]_<f = C[X]_<n f
is a DIRECT sum (equivalently coefficient basis). For any 1<=g<=h set
   F_i^s(X)=F_i(X) (X-s lambda_i)^g.
Two simultaneous generic conclusions as polynomial/rational rank open in scalar s:
   (a) sum_i F_i^s C[X]_<f has dimension n f (injective);
   (b) sum_i F_i^s C[X]_<f+1 equals C[X]_<n f+g+1 (surjective).
If g=h then (b) is a direct sum, as n(f+1)=n f+h+1.

Proof of (a): at s=0, F_i^s=X^g F_i, so (a) holds by old independence. Hence a nonzero coefficient minor polynomial in s exists and (a) holds for generic s.

Proof of (b): write general L_i=A_i+b_i X^f with deg A_i<f. The coefficient map
   theta_s(A,b)=sum_i F_i(X)(X-s lambda_i)^g (A_i+b_i X^f)
takes values in P_<nf+g+1 (max degree nf+g). Split outputs into HIGH rows degrees g through nf+g (nf+1 rows) and LOW rows degrees 0 through g-1 (g rows).

At s=0, the nf-dimensional A-coordinate space maps bijectively onto degrees g..nf+g-1 by old hypothesis. Choose once a top vector b^* with sum_i b_i^*=1; its X^f leading contribution has leading coefficient one at degree nf+g by monicity. Thus on domain W=(all A) ⊕ C b^*, HIGH block at s=0 is square invertible. It remains invertible over C(s) and as formal power series at s=0. Split the b-space as C b^* ⊕ U, where U={b: sum b_i=0}, dim U=h. For each b∈U, solve uniquely for correction in W making HIGH rows of theta_s vanish exactly. This is linear in b, rational in s with denominator nonzero at0, hence formal power series. Write corrected b(s)=b+c(s)b^* and A(s). At s=0, top-row equation forces c(0)=0, and HIGH equations are precisely
   sum_i F_i(A_i(0)+b_i X^f)=0,           (1)
after division by X^g. Such unique A_i(0) exist because degree of sum_i b_i X^f F_i is at most nf-1 (sum b_i=0). Define v_i=F_i(0) A_i(0)(0), where first (0) is s=0, second X=0. Evaluating (1) at X=0 gives sum v_i=0 since f>=1. The linear map U→{v:sum v_i=0} is injective: if all v_i=0, all A_i(0) divisible by X because F_i(0)!=0, then divide (1) by X. Coefficients become A_i(0)/X+b_i X^(f-1) of degree<f. Old directness forces all zero; extracting degree f-1 (A_i(0)/X has degree <=f-2, with identically zero understood at f=1) gives b_i=0. Equal dimensions h imply that b→v is an isomorphism.

For each corrected b, LOW output row k (0<=k<g) has as formal series in s:
   coeff_X^k theta_s(A(s),b(s))
    = s^(g-k) [(-1)^(g-k) binom(g,k) sum_i lambda_i^(g-k) v_i + O(s)] .      (2)
Indeed the coefficient of X^(k-l) in (X-s lambda_i)^g is binom(g,k-l)(-s lambda_i)^(g-k+l) for 0<=l<=k. The l=0 term uses constant coefficient of F_i(X)(A_i(s)+b_i(s)X^f), equal at s=0 to F_i(0) A_i(0)(0)=v_i. Higher l>=1 have at least one extra factor s. All corrected coefficients are formal power series, justified by invertible HIGH block. This proves exact divisibility and leading coefficient in (2).

The g linear functionals sum lambda_i^j v_i for j=1,...,g on sum-zero hyperplane are independent: adding the j=0 all-ones row, j=0..g gives g+1<=h+1=n Vandermonde rows independent on full C^n. Their restrictions to kernel of j=0 therefore have rank g (quotient row relations would otherwise contradict this). Since b→v iso, choose a g-dimensional subspace of U on which these LOW leading rows invertible. Scale LOW row k by s^{-(g-k)}; resulting g-row matrix has nonsingular minor limit at0 by (2). Thus on corrected kernel of HIGH, LOW output has rank g over C(s). Together HIGH nf+1 plus LOW g, theta_s full coefficient rank nf+g+1. Clearing the high-solve denominator shows a genuine nonzero minor polynomial in s in the original uncorrected map. This proves (b), not merely formal expected dimension.

We can choose complex nonzero s satisfying (a),(b) simultaneously, because finitely many nonzero polynomial minors and denominators. New monic F_i^s have nonzero constants. This allows arbitrary iteration when g=h. All lambda_i remain FIXED.

## 3. Consumption in genuine owner incident product factors

Take owner core labels index i=1,...,n. In M×N core grid, let Omega denote all cells except the n matched diagonal owner centers (i,i). Choose physical first vectors x_i=e_i for i=1,...,h, x_n=ones; core labels for ordinary owners are row and col coordinate vectors i. A-arm annihilates all n diagonal entries in every first component; other arms of owner i delete its row and column in its first-vector contraction. Thus actual conormal, after arbitrary first-axis radial marks, is h vectors v_i belonging to actual scalar kernels K_i for i=1,...,h, with sum in K_n.

Use independent row parameters alpha_i (M indices) and col parameters beta_j (N indices); xi_ij=alpha_i beta_j. Define physical incident polynomials
   F_i(X) = prod_{j in all cols,j!=i}(X-alpha_i beta_j)
            prod_{k in all rows,k!=i}(X-alpha_k beta_i),
each monic degree L=M+N-2. We prove their needed coefficient independence/surjection by exhibiting a product-parameter specialization. Begin the n owner parameters alpha_i=beta_i=lambda_i as in §1 (all nonzero distinct; independent basis at f=2, L=2h). Let p=M-n, q=N-n. There are p+q new extra parameters, separate on row and col axes. Partition those extra labels into blocks of h and one final remainder block g=(p+q) mod h, exactly preserving their physical axis assignment; arbitrary subsets allowed, no need p,q individually divisible by h. For each full block, specialize ALL its literal new parameters to a common value s, regardless of row/col assignment. Because owner alpha_i=beta_i=lambda_i, each new coordinate parameter contributes exactly a factor X-s lambda_i to F_i (the corresponding new incident cell is offdiagonal). Thus each full block multiplies all F_i by (X-s lambda_i)^h, EXACTLY the lemma's new factors. Choose its own nonzero s to satisfy lemma (b) direct basis. Old owner lambda_i stay fixed, previous extra factors unchanged. Repeat until full blocks exhausted.

After all full blocks, put f=2+floor((p+q)/h), so current degree h f. If remainder g=0, we have a direct basis sum F_i C[X]_<f = C[X]_<n f. If 0<g<h, all final g actual extra parameters specialize to one new scalar s as before. Lemma (a),(b) gives simultaneously (for a suitable nonzero s)
   sum F_i C[X]_<f injective,
   sum F_i C[X]_<f+1 surjective onto degree<n f+g+1.
Now degree L=h f+g. This proves exact coefficient minors polynomial in the full original row/col parameters nonzero, at a specific specialization obeying actual product factor structure. We DO NOT evaluate any scalar Vandermonde kernel at this specialization with repeated products. Instead use these nonzero minors as rank opens in the irreducible full parameter space (C*)^(M+N), and intersect with the nonempty open of distinct xi_e over e∈Omega. Distinct products is nonempty because for distinct ordered pairs the independent-variable monomials alpha_i beta_j differ. All needed rank properties therefore hold simultaneously with genuine distinct product points. This last open is where actual labels are chosen; specializing repeated parameters was legitimate only for proving coefficient minor nonvanishing.

## 4. Actual Vandermonde kernel and exact all-u marked rank

Return to true xi on Omega distinct; P=|Omega|=MN-n. For 0<=u<=P take the actual radial pure-core labels indexed s=0,...,u-1 with row coordinates alpha_i^s and col coordinates beta_j^s. All h components see the same scalar Vandermonde kernel K, dim H=P-u. Lagrange weight w_e=1/prod_{e'!=e}(xi_e-xi_e') identifies
   C[X]_<H -> K,  Q -> (w_e Q(xi_e))_e
as in the previous head-only proof: weighted moments with s<u vanish by degree<=P-2; injective by degree<H<=P; dimensions equal. K_i consists of K vectors zero on actual row/column i. Under this representation,
   K_i ≅ F_i C[X]_<H-L
when H>=L, otherwise {0}; all incident roots are distinct, so divisibility exact. The actual h-component conormal with sum in K_n has dimension
   sum_i dim(K_i) - dim(sum_i K_i)
(the signs from sum condition harmless). This is the kernel dimension of addition map on all n independent K_i copies, with last component uniquely determined by first h.

The raw conormal before aux is D0=h MN - n(h+L)=h P - n L. It is nonnegative: at M=N=n, D0=h*n*(h-2)>=0; increasing one core dimension by1 increases D0 by h*(other dimension)-n>=0 since other dimension>=n,h>=2. Define
   u_L=floor(D0/h)=P-ceil(n L/h),
   u_U=ceil(D0/h)=P-floor(n L/h).
Both nonnegative and <=P, H for each >=L, as L=h f+g with f>=2. We verify the two adjacent critical aux counts in the same distinct product parameter open of §3.
* If g=0 then H=n f at u_L=u_U, and H-L=f. The direct sum basis from §3 has sum rank H; sum dimensions n f=H, so conormal0 exactly. Raw equals ambient.
* If 0<g<h:
  - At u_U, H=n f+g, H-L=f. §3 injectivity gives conormal0, actual ambient rank.
  - At u_L, H=n f+g+1, H-L=f+1. §3 surjectivity gives actual conormal dimension n(f+1)-(n f+g+1)=h-g. This equals h H-n L = D0-h u_L, the exact raw deficit. Thus actual tangent+radial rank attains raw independent count.
For any u<=u_L, remove later radial marks from independent raw configuration at u_L; each ordinary tangent dimension h+L and radial dimension h attains raw count since their sum did. The retained family still independent; actual raw rank exact. For u>=u_U append after actual ambient saturation (any labels). Since u_U-u_L<=1, every u covered. Generic rank follows from actual nonzero minors and universal min(raw,ambient) bound. No replacement of actual row/col labels by generic unrelated roots occurred.

## 5. Broad perfect ordinary root family and scope

Every h>=2, any sorted A,B>=h+1, and C>=B with h|C satisfying
   C = h A B/(h+1) - A - B +2
integer, is an actual ordinary perfect root with exact all ordinary ranks. Indeed S=A+B+C-2=h A B/(h+1), R=ABC/S=(C/h)(h+1) integer. Split C into C/h width-h slabs, each owning n=h+1 ordinary points. Other owners contribute exactly u=R-n first-axis aux in each slab. The actual local raw count is n(h+A+B-2)+h(R-n)=n(A+B-2)+hR; because R=AB-n(A+B-2)/h (from S expression), equals h A B. Therefore §4 gives actual full slab at this u. Each slab's true rank-full open in its local mark parameters pulls back nonempty to common supported physical parameter product: own slab marks and all other owners' two core labels vary independently. Nonempty opens intersect; actual parent tangent span contains direct sum of full slabs, full ambient at perfect R. Removing/appending ordinary owners yields all ranks. This consumes the new all-strip theorem and includes the head-only family (A,B,C)=(h+1,h+1,h(h-1)) for h>=3. Example infinite p,q variation: A=B=(h+1)(1+h j) with any integer j>=0 (h>=3 ensures C>=B), then h+1|AB and A+B-2 divisible by h, so C as above integer multiple h, satisfying S expression. For h>=5 reduced density denominator h unbounded, not merely previously covered q<=4. No external novelty claim.

Full scope is exact marked (h,M,N;t=h+1;u,0,0) for every h>=2,M,N>=h+1,u>=0 and its genuine ordinary consumers. This does not solve arbitrary t, t>min(M,N), arbitrary other-direction aux, mixed populations, or universal prescribed 3factor dimensions. No broad finite scan, no finite-field witness, no Lean result. Independent audit requested for §2 formal leading-row lemma, §3 exact product factor induction, §4 conormal dimension and adjacent thresholds, and §5 common actual ordinary slab consumer.
