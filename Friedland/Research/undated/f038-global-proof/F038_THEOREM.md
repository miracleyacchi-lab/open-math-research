# F-038-global — Universal Euclidean increments and explicit two-band perfect-family theorem

Date: 2026-12-02 JST. Paper-level mathematical proof; exact finite audits. Not a solution of the entire Friedland conjecture and not Lean accepted. No novelty claim relative to the literature. This extends F037 without requiring separately searched starting and increment certificates for the two stated marked-count bands.

## 1. Definitions and mixed increment

Let A=C^a, Z=C^n. Fix m marked pairs (x_s,z_s), and set U={H in (A tensor Z)*: H(x_s,z_s)=0 for every s}. In the local a*B*n tangent problem, the m marked points have middle factors equal to distinct coordinate vectors, and all remaining (dummy) points have third factor zero. Its annihilator before imposing dummy equations is exactly the direct sum of m spaces N_s and B-m copies of U, where N_s={H in U:H(x_s,-)=H(-,z_s)=0}. A dummy (x,y,0) imposes the genuine vector equation sum_j y[j] H_j(x,-)=0. This follows by differentiating the original three-factor parametrization; no abstract generic-dimension assumption is used.

Put d=an-m>=n, g=gcd(d,n), p=n/g, Q=d/g. The mixed increment is the square map on p new middle coordinates given by m marked scalar evaluations on each coordinate and Q dummy vector evaluations of dimension n. It has mp+nQ=anp rows. We prove its invertibility for some actual marked pairs and dummy products under the following integer condition.

### Weighted packing lemma

For every d>=n>=1 there is a positive integer weight list W with sum d and entries <=n, and Q=d/g indexed subsets G_l of the list, each of weight exactly n, such that each item belongs to precisely p=n/g subsets. Repeated subsets are allowed. The number F(d,n) of weights in this construction equals the sum of the Euclidean algorithm quotients for (d,n).

Proof: If n divides d, use d/n weights n and their singleton subsets, so p=1. Otherwise write d=kn+s, 0<s<n. Recursively construct the list and subsets for (n+s,s), whose gcd remains g. Complement each subset inside this residual list: its new weight is n, each item occurs (n+s)/g-s/g=n/g times. Adjoin k-1 weights n, each with p singleton copies. The total group count is (n+s)/g+(k-1)n/g=d/g; total weight is d. Termination follows from the strict decrease of the second argument. F(d,n)=k-1+F(n+s,s)=k+F(n,s), since adding s to the first argument increases its first quotient by one. This is the Euclidean quotient sum. Also F(d,n)<=d/g: induct on n, and for s>0 use F(d,n)<=k+n/g<=d/g, the last inequality being (k-1)n/g+s/g>=k. The divisible case is immediate. QED.

### Increment theorem

If a>=F(d,n), the mixed increment exists over Q. More generally any list of at most a weights and subsets satisfying the lemma's incidence and sum conditions is sufficient, even if shorter than the Euclidean list.

Pad the list with zero weights to a rows. For each row i, choose w_i distinct rational nodes, all nodes globally distinct. Let U_i be the span of the covectors (1,lambda,...,lambda^(n-1)) at its nodes. Mark x=e_i paired with each of the n-w_i vectors of coefficients of T^j prod_{lambda in row i}(T-lambda), 0<=j<n-w_i. These vectors are independent and annihilate U_i, so the common annihilator U is exactly the row-direct-sum of the U_i. There are sum_i(n-w_i)=m marked pairs. For group G_l take the dummy first vector x_l=sum_{i in G_l} e_i and middle vector y_l=(1,l,...,l^(p-1)), l=1,...,Q. For an unknown tuple of p matrices H_j in U, the dummy equation becomes sum_{i in G_l} sum_{j=0}^{p-1} l^j H_j(e_i,-)=0. The group contains n distinct Vandermonde covectors in total; hence its subspaces U_i form a direct sum, and each individual row polynomial sum_j l^j H_j(e_i,-) vanishes. Each row with w_i>0 occurs at p distinct l, so Vandermonde interpolation kills every coefficient. Rows of weight zero already vanish. The original square mixed system is injective, hence invertible. The construction works with rational integer coordinates and is independent of a given base witness. QED.

**Simultaneous base and increment:** If a base local tangent has full span for some marked pairs, and the increment theorem has a witness for possibly different marked pairs, take a nonzero maximal-minor polynomial of the original base matrix and the nonzero determinant polynomial of the original mixed increment matrix. Both are polynomials in the same marked-pair parameters and independent dummy parameters. Their product is nonzero over the infinite field Q, so both conditions can hold at a single parameter choice (the marked middle factors in the base remain the distinct coordinate vectors). Pad the old dummy middle factors with zeros; reuse the increment dummies on each new disjoint group of p middle coordinates. The marked conditions force each new dual column into U and the increment kills these columns; the old dual columns vanish by the base. Thus all (a,B0+Lp,n;R0+LQ,m) have full tangent for L>=0. The argument does not assume the special grid marks of the base are the special row-supported marks of the increment.

## 2. Explicit bases in two marked-count bands

Let n>=3, a>=n+1, and h in {0,1}. Set m=(a-1)(n-1)+1-h, B0=m+h, R0=m+ha, d=an-m=a+n-2+h. The local tangent in format (a,B0,n) with exactly m marked points and R0-m dummy points is full, by the explicit constructions below. The dimension count is exact: nR0+m(a+B0-2)=anB0.

Use marked pairs indexed by (i,j), 1<=i<=a-1, 1<=j<=n-1, with x_ij=e_i+j e_0, z_ij=f_j+i^j f_0. Their middle factors are distinct basis vectors v_ij. The marked scalar equations defining U read H_lk+k H_0k+l^k H_l0+k l^k H_00=0 for all positive l,k. Thus the first row/column determine the interior of any H in U. For s=(i,j), impose also the two marked variation equations, H(x_s,-)=H(-,z_s)=0. Then H_i0=-j H00 and H_0j=-i^j H00. Substituting the row-i constraint gives (k-j)(H_0k+i^k H00)=0, and substituting the column-j constraint gives (l^j-i^j)(H_l0+j H00)=0. Since these differences are nonzero for different indices, the normalized N_s is one-dimensional, generated by the bilinear form T_s with T_s00=1, T_s(0,k)=-i^k, T_s(l,0)=-j, and T_s(l,k)=k i^k+j l^k-k l^k. Direct substitution verifies all constraints, including the two full variation equations. No unspecified genericity hypothesis is used in this calculation.

### h=0

Add the marked origin pair (e_0,f_0) with its own distinct middle coordinate. Its scalar constraint forces H00=0, so the marked-column spaces of every grid point vanish. The column for the origin has first row and first column zero from its two tangent conditions; the other scalar constraints then give zero interior. There are no dummies and no extra columns. All dual components vanish.

### h=1

Use only the grid marks, and one extra middle coordinate v_*. Every old dual column is H_s=t_s T_s. Introduce a dummies indexed by l=0,...,a-1. Assign mark s=(u,v) to row i(s)=1+((u-1+v) mod (a-1)). For dummy l take first factor e_l, middle factor v_*+sum_{s:i(s)=l} v_s, third factor zero (sum empty at l=0). The dummy equations give H_*(e_0,-)=0 and H_*(e_i,-)=-sum_{s:i(s)=i} t_s T_s(e_i,-). Since H_* is in U, evaluate its scalar constraint at each mark t=(i,j), and use T_s(x_t,z_t)=0 to obtain

    sum_{s:i(s)=i} t_s j (i^j-u_s^j)=0, j=1,...,n-1.

For each target row i, exactly n-1 marks are assigned, with n-1 pairwise distinct source rows u_s, all different from i. This uses a-1>=n. The matrix (i^j-u_s^j) is invertible: any dependence would give a dependence among the n Vandermonde vectors (1,u,...,u^(n-1)) at the n distinct nodes i and the source rows, by supplying the coefficient at i to make the first coordinate zero. The row factors j are nonzero. Therefore all t_s vanish, and then all H_*(e_l,-) vanish. QED.

## 3. Global perfect-format theorem

For all integers n>=3, a>=n+1, b>=a with n dividing b, and h in {0,1}, set m=(a-1)(n-1)+1-h, d=an-m, r=mb/n. If c=m(a+b-2)/d is an integer, then

    grank_C(a,b,c)=r.

Indeed the Euclidean weight count satisfies F(d,n)<=a. If d=2n-1, then h=0,a=n+1, and F=1+1+(n-1)=n+1. Otherwise d>=2n. For d=kn+s with s>0, k>=2, F(d,n)<=k+n. Since a=(k-1)n+s+2-h>=k+n (check k=2: s>=1, h<=1; k>=3: n>=3), this suffices. If s=0, F=k<=a. This proves the row budget in every stated case.

The equation d c=m(a+b-2) gives r(a+b+c-2)=abc. In addition, d(c-B0)=n(r-R0), where B0=m+h and R0=m+ha. Since b>=a>=n+1 is a multiple of n, b>=2n. Thus c-m=m(b-n-h)/d>0, and integrality gives c>=B0; the identity implies r>=R0. With g=gcd(d,n), the integer difference c-B0 is divisible by n/g, so the repeated extension of section 1, using section 2's base, proves full local tangent in (a,c,n; r,m).

For the original (a,b,c) tensor, split the b-axis into L=b/n groups of n coordinates. Allocate disjoint marked label sets of size m, so all r=mL labels are used exactly once. For each group its marked tangent is full by the preceding result. The nonzero minors for these finitely many groups are polynomials on the SAME global affine parameter space (common first/long-axis factors, independently chosen third factors supported in their assigned group). Each polynomial is individually nonzero by the local witness and label permutation. The product is nonzero, so choose a common specialization. First- and long-axis variations for any point live in its assigned group; variations of the split-axis factor are independently available in every group. The local spans therefore give the full original tangent image. Dimension count gives the matching lower bound. No additional points are used.

The dimensions lie in the ordered critical range: m-d=(a-2)(n-2)-2h>=0, implying c>=b. To show c<=(a-1)(b-1), note d(a-1)-2m=(a-1)(a-n+h)-2+2h>0, and d(a-1)>m. The difference d(a-1)(b-1)-m(a+b-2) is therefore positive at b=a and increasing in b. In particular the conjecture's defective a=3 case is not included.

Example: for arbitrary odd n>=3 and L>=2 choose a=n+1, h=1. Then d=2n, m=n(n-1), b=nL, c=(n-1)(n(L+1)-1)/2, and the rank is n(n-1)L. More generally for h=0 integer widths always exist by taking b=n(1+(d/gcd(d,m*n))*T) with sufficiently large integer T. No finite upper bound on any of the three dimensions is needed.

Rank plateaus: for a perfect endpoint c, projecting to c-delta yields the same expected ceiling r exactly when (ab-r+1)delta<a+b+c-2, with dimensions still admissible. This follows directly from the ceiling inequality; no further certificates are needed for these widths.

## 4. Verification and limits

Executed `python verify_F038.py` with NumPy 2.3.5, Numba 0.65.1. Exact 1425 Euclidean packings and 4602 row-budget checks. GF(1009) and GF(1013): both bases and increments in five (a,n) formats, 20 original base Jacobians and 20 original mixed square matrices full rank. Six additional increment checks for F037's three settings: (a,n,m)=(5,6,20),(5,9,30),(6,6,25), all full in both fields. For the last use the shorter weight list (3,3,2,1,1,1) and groups (0,1), (i,2,3+j) for i=0,1 and j=0,1,2, and (i,3,4,5) for i=0,0,1,1; this gives 11 groups of weight 6, each item occurring 6 times. Thus even those three increments can be proved without finite-rank search, although their previously verified bases are not all replaced by section 2. Two entire three-factor Jacobians (5,9,18;r27) and (6,10,28;r40) verified full rank 810 and 1680 in GF(1009) on first deterministic random common-factor attempts. These are regression checks, not the infinite proof. No lean/lake executable in the environment, no Lean kernel verification or official PR modification.

Scope: the exact global theorem requires m in the two displayed bands, n|b, and the integrality condition. It does not prove all rational ratios or arbitrary rank rounding. For general deficit h>=2 the obvious deleted-grid specialization is insufficient: a missing interior basis covector can annihilate every retained coordinate-supported mark equation even after the proposed row-coordinate dummies, so a new perturbation or different base is needed. The Euclidean list row budget is sufficient, not necessary. The original conjecture still remains open in this project. Reference: Friedland, arXiv:0805.3777, Conjecture 5.1; Abo, Ottaviani, Peterson, Induction for secant varieties of Segre varieties, Trans. AMS 361 (2009), 767–792. The constructive statements in this note are derived here, not attributed to either paper.
