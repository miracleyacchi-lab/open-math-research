# General binary one-surplus corner transfer and two-sided mixed families

Extends the five-factor gap-three proof (AOP-Certificate-FiveFactor-Gap3-Uniform.json), independently mathematically audited. This is a new exact mixed statement on actual Segre tangent spaces and actual common-axis fibers. It is not a full AOP proof or formal Lean verification.

Let k>=3, q=2^(k-1), W=(C^2)^(tensor k), A_n=C^n, B=C^(n+delta), with dimensions positive. A mixed state consists of r full affine Segre tangent spaces, alpha A-directed fibers A_n tensor (w tensor b) at independently chosen actual pure W,B marks, and beta B-directed fibers B tensor (w tensor a) at independently chosen actual pure W,A marks. Call it independent if its span dimension is
r D + alpha n + beta(n+delta), D=2n+delta+k-1.
All mark parameters range over the actual irreducible product of the corresponding vector-factor charts. The expected codim is rho=2q n(n+delta)-rD-alpha n-beta(n+delta).

## Transfer theorem

Fix alpha,beta,delta and r=qn+1-beta>=0. Assume:
(i) the actual mixed state at n is independent;
(ii) its codim rho>0;
(iii) r+alpha<=q((n+delta)-k+1), so b=n+delta>=k-1.
Then the mixed state at n+1, b+1 with r+q full points and the same alpha,beta partial counts is independent.

Arithmetic: rho(n)=[q(delta-k+1)-2-alpha+beta] n -(delta+k-1)+beta(k-1). The A-edge quotient after the old marks has dimension qdelta-1+beta-alpha. The capacity condition says this is >=q(k-1). The new expected codim is rho(n)+q(delta-k+1)-2-alpha+beta, which is nonnegative under (ii),(iii).

## Proof of the transfer

The exact one-line component-spanning lemma in section 3 of FIVE_FACTOR_GAP3_UNIFORM.md holds for any k>=3. For precision, write W=C² tensor H, H=(C²)^(tensor(k-1)) with q coordinate words. The same explicit witness uses q pure marks over each A basis vector a_j, namely graph D_j with diagonal entries all qn distinct, and a single extra pure mark w0 tensor sum a_j. Use Hadamard bases in all k-1 smaller factors. Parity projections on H are (I+J)/2 and (I-J)/2, where J complements every bit. Hence J decomposes into q/2 disjoint 2x2 coordinate-pair swap blocks. The graph U(t,u) of tP_E+uP_O is the span of the even words in the actual parity frame. The determinant roots for each coordinate pair are the same distinct nonconstant fractional-linear functions as before. Choose two generic distinct u values, and at each choose all qn/2 distinct simple t poles, none equal to u. The one-dimensional kernel at each pole is supported on its coordinate pair and the two entries are neither equal nor opposite. Every Hadamard coordinate is a nonzero multiple of their sum or difference because complementary words have signs differing by the Hadamard parity. All residues of the graph-projection vector are nonzero for one generic pure w0, by the same spanning argument. Since k>=3 there are at least two distinct t roots per j for each u. The annihilator argument then vanishes on C² tensor H_E tensor a_j by two t values and on C² tensor H_O tensor a_j by two u values. Thus the individual even-word components of the kernel lines over finitely many frames span W tensor A_n. The finite-frame property is open on the actual qn+1 W,A mark tuple. This proof does not assume arbitrary subspace genericity.

In the mixed transfer, the B-edge old marks consist of the r full original W,A labels and beta B-fiber W,A labels, precisely qn+1 independent pure product marks generically, so the above lemma applies without changing them. The A-edge old projected marks come from the r original W,B labels and alpha A-directed fiber W,B labels. They can be independent in Q tensor B, Q=W/U, with quotient coordinates at each odd word of dimension >=k-1: assign the r+alpha actual marks to odd words and coordinate B marks, using at most b-k+1 marks per odd word. The capacity inequality guarantees enough such distinct labels. These conditions are nonempty opens; an old independent mixed state is a nonempty open by assumption.

Embed old full points and fibers into the interior W tensor A_n tensor B, extend each actual A-fiber to A_n plus C a_* (gaining one A-edge column), each B-fiber to B plus C b_* (gaining one B-edge column). Each old full point gains its new A and B derivative columns. Add q actual corner points e_i tensor a_* tensor (b_*+h eta_i), where e_i are even parity words and eta_i in old B. Exactly as in the five-factor proof:

- Zero-order interior is the old independent mixed span, of proper codimension rho.
- A-edge quotient is Q tensor B modulo the r+alpha projected marks, with no zero-order dependencies.
- B-edge is full, with precisely one kernel relation lifting the old qn+1 full/partial W,A marks to R=sum_i e_i tensor R_i in U tensor A_n.
- Corner W-block kernel is the direct sum, over its q odd words, of the k neighboring even-word coefficients with sum zero. It has dimension q(k-1).

K_0 from the corner maps under first variation into A-edge quotient by each odd word's k-1 independent neighbor differences of eta_i. This is injective on a nonempty open: at the actual coordinate-mark witness above, every odd quotient has dimension >=k-1, so its individual difference-map full rank is a nonempty open in eta. Their intersection is nonempty.

The B-edge relation maps under first variation to -sum_i e_i tensor R_i tensor eta_i modulo the old interior mixed span. To show nonzero on a nonempty open, use an actual old tuple with independent interior and finite-frame component-spanning property on its combined r+beta W,A marks. Both are nonempty open conditions in the same irreducible actual parameter space (the full projection to W,A marks allows arbitrary B choices, and B fibers already have just these marks). Since the old mixed span is proper, at least one frame and component's B-product space lies outside it; select eta giving nonzero image. Nonzero image is an open rank condition. It intersects the K_0 open and all original rank opens.

Consequently every zero-order dependency (q(k-1)+1 total) is repaired by the injective first-order map into two separate direct quotient blocks. Dividing corresponding kernel columns by h proves full independence at a generic nonzero h, as before. This proves the transfer theorem with actual standard tangent and fiber columns.

## Explicit seed-free consequences

Let beta=q+1, r=q(n-1), and k-1<=delta. At n=1 there are no full points. Since A_1 has dimension 1, beta B-fibers are independent by choosing beta distinct W coordinate pure marks (beta<=2q); then alpha A-directed fibers are just pure radial lines in W tensor B, and can be added independently up to the remaining dimension (q-1)(delta+1), because pure points span the whole space. This proves the seed without computation.

### Constant-codim family

If k-1<=delta<q(k-1), put alpha=q(delta-k+2)-1. This meets capacity and seed budget; rho(n)=q(k-1)-delta>0 independent of n. Thus for every n>=1 the actual mixed state is independent. In particular delta=q(k-1)-1 gives rho=1; adding one actual full tangent fills since its radial can be chosen outside the codimension-one span. All r (below and above these two critical values with alpha,beta fixed) then have expected dimension. This is an infinite all-rank **mixed** family, not a pure-secant family.

At delta=q(k-1), take alpha=q(delta-k+2)-2. Then rho(n)=n>0, seed holds and transfer gives the analogous all-n mixed independence.

### Exact mixed perfect seeds

If k-1<=delta<=q(k-1)-2, put alpha=q(delta-k+2), beta=q+1, r=q(n-1). Here rho(n)=q(k-1)-delta-n. The n=1 seed holds with positive codim. Transfer applies from each n for which rho(n)>0 and terminates at n=q(k-1)-delta, where rho=0 and the actual mixed span is both independent and fills exactly. This is a seed-free theorem for exact two-sided mixed perfect states; no numeric or abstract subspace substitute is involved.

## Notes

For beta=alpha=0, k=3 and delta=3, r=4n+1: this recovers the independently audited five-factor gap-three lower induction. For k>3 or larger gaps, the one-surplus theorem alone does NOT give the pure format's critical lower ranks when the excess r-qn is larger than 1. New multi-relation repair is required. These two-sided mixed exact families can instead be consumed as real child states in future splitting constructions, preserving all partial-fiber counts and their common directions. No H3 or Lean was executed.
