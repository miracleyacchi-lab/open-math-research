# Dual one-deficit repair and eventual upper ranks for all small gaps with many binary factors

This is a new mathematical proof for independent audit, not formal Lean verification. It complements the stable lower and perfect-gap results. For every k>=5 and fixed integer gap 0<=delta<=k-2, the pure Segre format (2 repeated k times,a,a+delta) has expected dimension at both critical ranks, hence every rank, for every sufficiently large a. In particular equal large axes delta=0 are included. The new ingredient is a dual actual-mark spanning lemma, giving genuine first-order filling transfers rather than a dimension count or presumed generic Grassmann subspace.

## 1. Exact notation and dual pure mark lemma

Let W=(C²)^(tensor k), q=2^(k-1), A=C^n, Y=W tensor A. A parity frame is a tensor product of bases of the k binary factors; U(g) is its q-dimensional even-word span. Let M be the span of qn-1 actual independent pure Y marks, chosen from the product irreducible parameter space.

**Dual lemma.** For a general such mark tuple there is a finite list of actual parity frames g for which M+U(g) tensor A has codimension one in Y and the annihilator lines of these hyperplanes span M^perp. Equivalently, their intersection is exactly M. This holds for every k>=2,n>=1.

### Explicit mark witness and residue proof

Write W=C² tensor H with H=(C²)^(tensor(k-1)), dimension q. Fix its standard coordinate labels z and one distinguished label z0 (all-zero word). Write A basis a_j for j=1,...,n. Choose a scalar d0 and scalars d_{j,z} (z!=z0) all distinct and distinct from d0. Put D'_j=diag(d0 at z0, d_{j,z} at other z). Let M_j be the span of the q-1 pure W marks (1,d_{j,z}) tensor e_z for z!=z0. Let w0=(1,d0) tensor e_{z0}. Then M'_j=M_j plus span w0 is the q-dimensional graph of D'_j. Our actual qn-1 pure Y marks are:
- all (1,d_{j,z}) tensor e_z tensor a_j for z!=z0 (n(q-1) marks),
- w0 tensor(a_j-a_{j+1}) for 1<=j<n (n-1 further marks).
These are independent because the first group uses z!=z0 and the second uses only z0 with independent A differences. Their span M is explicitly
M = (direct sum_j M_j tensor a_j) + {sum_j c_j w0 tensor a_j : sum_j c_j=0}.

For a nonempty subset I of H's binary positions choose Hadamard vectors (1,1),(1,-1) in positions I, standard coordinate vectors in other positions. Let J be the parity sign operator (plus on even words, minus on odd words) in that product basis. In original coordinates it is the signed permutation complementing exactly the bits I, with sign given by the fixed bits outside I. Thus J is symmetric and J²=I. With first-factor basis (1,t),(1,u) for t!=u, U(g) is the graph of
T=(t+u)I/2+(t-u)J/2
over H, by the even/odd decomposition. For generic t,u every D'_j-T invertible, so U is complementary to M'_j. Since M is contained in the direct sum of M'_j tensor a_j, it follows M intersect (U tensor A)=0; M+U tensor A is of dimension 2qn-1.

In each W coordinate j, define the linear covector F_j=(f0_j,f1_j) (both H coefficient vectors) by
 (D'_j-T) f1_j = e_{z0},  f0_j=e_{z0}-D'_j f1_j.
Since T is symmetric, it annihilates the graph U: f0_j+T f1_j=0. It annihilates M_j and F_j(w0)=1 because f0_j+D'_j f1_j=e_{z0}. Consequently
 F_g=sum_j F_j tensor a_j^*
annihilates M (including each difference mark) and U tensor A; it is the nonzero normal of their hyperplane.

For any z!=z0, take I exactly its different bits from z0. The block of J on the pair z0,z is ordinary swap (the sign from other bits is +). All other blocks of D'_j-T do not act on the right-hand e_{z0}, so F_j is supported on that pair as a rational function of t. Let d1=d0 and d2=d_{j,z}, which differ. Its determinant root at fixed u is
 t=((d1+d2)u-2d1d2)/(2u-d1-d2),
identical to the previous simple-pole graph calculation. For fixed z the n root functions for different j are distinct nonconstant fractional-linear functions (their fixed point pairs {d0,d_{j,z}} differ). Choose two distinct u values avoiding the finitely many root coincidences, poles, d1,d2 and t=u cases. For each j the pair matrix has a simple determinant root at its t, and its one-dimensional kernel has both pair coordinates nonzero, since its off-diagonal is nonzero. Therefore the inverse applied to e_{z0} has a nonzero simple pole (left-kernel evaluation nonzero). The residue of F_j is ( -D'_j x, x ), with x the pair kernel, and so lies in the annihilator of M'_j. No other F_l has a pole there, by the distinct roots of their z0,z blocks. Other coordinate blocks may be ignored as their rational solution is zero; calculations are performed at nonsingular admissible t and extended as rational identities.

For the two selected u values the pair kernel lines are independent. Indeed in the +/- basis of the pair, the matrix D'_j-T has entries [[m-t,l],[l,m-u]], where m=(d1+d2)/2 and l=(d1-d2)/2!=0. The kernel coordinate ratio x_minus/x_plus=-l/(m-u) varies injectively with admissible u, and x_plus nonzero. Thus the residue covectors from the two u values span both corresponding coordinate graph-annihilator directions in M'_j^perp.

Let v=sum_j v_j tensor a_j be annihilated by all the F_g. In each above family (fixed I,u), sum_j F_j(t,u)(v_j) is an identically zero rational function of t. At the simple pole for j its residue implies v_j annihilates that residue covector. Using the two u values and every z!=z0 shows v_j annihilates all q coordinate graph-annihilator directions, hence v_j belongs to M'_j. Write v_j=m_j+c_j w0. On admissible frames, F_j(m_j)=0 and F_j(w0)=1, so sum_j c_j=0. This is exactly membership in M. Conversely each F_g annihilates M. Thus the annihilators span M^perp.

There are finitely many vectors needed to span any finite-dimensional space, so retain a finite list of admissible frames g occurring in this argument. For varying actual qn-1 pure Y marks, at all these fixed frames the ranks of M and of M+U tensor A and the full rank of the list of normal covectors are open conditions via nonzero minors and rational kernel charts. They hold at the constructed witness and hence on a nonempty Zariski-open set in the actual mark parameter space. This proves the dual lemma. In particular no arbitrary subspace model is used.

## 2. Genuine old relation movement in a mixed state

Consider a mixed Segre state of r actual full tangents, alpha A-directed fibers and beta B-directed fibers, at W tensor A tensor B, with actual pure-factor labels. Write b=dim B, D=n+b+k-1. Assume r+beta=qn-1. The corresponding r full W,A labels and beta B-fiber W,A labels form M. Their generic independence holds (less than dim Y), and all the following nonempty opens can be imposed in the original mixed point parameter space.

Use all B-direction columns at each full point, including its radial as a B-direction, and nonradial W,A tangent columns in a complement to its pure radial in T_Y (dimension n+k-1). Thus full tangent dimension is b+n+k-1 as required. Its B-mode columns and the beta B-fibers together have independent span M tensor B. For any full label p_i in Y, T_Y(p_i) intersects M in just its own radial line generically: fix this tangent of dimension n+k, and the qn-2 other Y radial marks can be selected independently modulo it since
(n+k)+(qn-2)<=2qn
for k>=2,n>=1. This is a nonempty open by actual pure marks spanning Y. Impose it for every full label. Likewise each existing A-fiber's Y subspace w_j tensor A has zero intersection with M generically, since n+(qn-1)<=2qn, and fixing that pure W label, generic pure M marks can be added independently. Impose all these finitely many conditions together with the dual lemma for M. The full parameter space of actual full and partial labels is irreducible, and the projections onto the relevant unconstrained mark groups permit every witness, so simultaneous satisfaction follows.

If the old mixed span is full and its column count exceeds ambient dimension, it has a nonzero linear relation. Decompose such a relation using the above actual columns: B-mode contributions in M tensor B; nonradial W,A tangent contributions v_i tensor b_i for full labels; A-fiber contributions (w_j tensor a_j') tensor b_j. Here v_i belongs to the chosen nonradial tangent complement and each w_j tensor a_j' belongs to that A-fiber's Y subspace. If every non-B contribution were in M, the stated intersection properties force each to be zero, so all its nonradial/partial coefficients zero, and B-mode independence forces the entire relation zero. Contradiction. Therefore some contribution v in Y lies outside M.

By the dual lemma choose a parity frame g with v outside M+U(g) tensor A. Enlarge B by a new coordinate b_*. Move just that full-point or A-fiber B label b_i to b_i+h b_*; all old A,W label factors unchanged. At a full point the B-mode directions can be kept literally the fixed B' basis, independent of the moved B point; the nonradial W/A tangent directions multiply its moved B coordinate. At an A-fiber the change is likewise exactly change of its pure B factor. Thus the old relation's first derivative has precisely the contribution v tensor b_* in the new B slice. If that slice's zero-order span is M+U tensor A, this derivative is nonzero in its unique quotient. No old B-mode columns change. The relation-to-cokernel nonvanishing is a rank-open condition in the actual old labels, frames and allowed movement scalars (choose an old kernel chart by pivots). The above shows nonemptiness jointly with old full rank. Hence it can be imposed simultaneously with any other individually nonempty rank-opens used below.

We use the surjectivity form of the first-order rank lemma: select base columns spanning the zero-order image, and kernel combinations whose first derivatives span the entire cokernel. Replace these combinations by their column images divided by h, possible as polynomial because constant term zero. At h=0 they form a spanning column set. A nonzero full-row minor persists generically at h!=0, so the original matrix is surjective. No need to repair surplus kernel dimensions not needed for spanning.

## 3. Dual one-axis and dual corner transfers

### 3a. B-axis only

From r+beta=qn-1, old full mixed state with positive excess e=rD+alpha n+beta b-2qnb>0, increase B by one and add q actual A-fibers with even W coordinate labels e_i and B label b_*. Old full B derivative and old B-fiber extensions contribute the r+beta pure Y marks M to the new B slice; new A-fibers contribute U tensor A. By the dual lemma this slice has codimension one and no dependencies. Old interior is full. Move old labels by the nonempty-open relation repair above; the new unique cokernel direction is filled by first-order derivative. Thus full spanning holds for actual moved labels, and column excess decreases exactly one: new columns number r+beta+qn=2qn-1 while ambient increases 2qn. This transfer is valid up to and including exact zero excess. (If starting instead at an independent mixed state, the same zero-order split already proves independence after enlargement and codim grows by one, which is a separate useful fact.)

### 3b. Simultaneous A,B extension

Suppose in addition b>=k-1 and
L=q b-(r+alpha) lies between 0 and q(k-1).
Enlarge A and B each by one, add q actual full corner points e_i tensor a_* tensor b_* on even parity words, and hold alpha,beta fixed. Extend existing full/partial labels into the enlarged dimensions in the evident way: each old full point has one new A and B derivative, each old A-fiber has one new A column, each old B-fiber one new B column.

At h=0 the interior is full. New-B edge has the same codim-one M+U tensor A as 3a; new-A edge contains U tensor B plus the r+alpha old full and A-fiber W,B marks, projected to Q=(W/U) tensor B. This projection is independent generically and leaves exactly L dimensions; the corner W span is full. In the corner relation space K0, each odd word receives its k neighboring even-word derivative columns, creating k-1 sum-zero coefficients. Move corner B labels to b_*+h eta_i. These k-1 difference vectors per odd word are the first-order K0 contributions to the new-A quotient.

Surjectivity onto that quotient is a nonempty open witnessed by actual coordinate marks: distribute the r+alpha projected odd W,B marks among odd coordinate words and B basis coordinates so that each odd quotient dimension is between 0 and k-1. This is possible because L=sum of those dimensions, 0<=L<=q(k-1) and b>=k-1. For each odd word the k-1 eta differences can span its quotient on a nonempty open, as their directions can be chosen arbitrarily for that word. All these opens intersect in the shared eta parameter space. Their direct sum gives surjectivity from K0 onto all L new-A quotient dimensions. No old interior assumption is used in constructing this open.

At the same time let old B labels move into b_* independently via movement scalars as proved in section 2. At h=0 an old-kernel relation with nonzero first-order image in the new-B edge remains available on a nonempty open. Corner K0 relations use only corner columns and map into the new-A edge, unaffected by old movements. An old relation uses only old columns; its first-order image lies in the new-B edge (the non-B contribution described above). Thus the two images give the entire zero-order cokernel in separate blocks. All necessary old full, mark and derivative rank-opens in the actual irreducible mixed tuple, frame and movement parameters intersect. The surjectivity rank lemma proves full span at a generic nonzero h. This is the exact dual corner transfer, increasing r by q and n,b by one while beta,alpha fixed.

## 4. Apply to all small gaps k>=5

Fix 0<=delta<=k-2, put d=k-1-delta>=1, H=q d/2, C=delta+k-1. Then
N/D=q a-H+H C/(2a+C).
For 2a>(H-1)C, the true critical lower is qa-H and upper qa-H+1. The stable lower rank is already proved by the uniform seed-free nearby-axis lower theorem AOP-Binary-Many-Factors-Two-Large-Stable-Lower-Uniform.md (even d=2p starts a=p, odd d=2p+1 starts a=p+2); use its independently audited/published version. We prove the upper.

### 4a. Mixed upper base at the perfect gap delta0=k-1

Use b=n+k-1, r=qn-1, beta=0, alpha=H+2. Its column excess is
e(n)=H n-2(k-1).
Its new-A quotient dimension L=q(k-1)-H-1 lies in [0,q(k-1)] and b>=k-1.

For k>=6 (all d), or k=5,d>=2, n0=1 gives positive excess. There is a direct actual upper witness at this n=1, B dimension k. Choose q-1 even W coordinate words, omitting one even word. At each selected word, take one full point with a generic B vector. Since A dimension one, these actual tangents cover the entire B slice for every selected even word and yield one B radial line at each of that word's k odd neighbors. Every odd word has k neighbors; those not adjacent to the missing even word receive k independent B lines generically and are full; the k odd neighbors of the missing even word receive k-1 independent lines generically (these finite nonempty minors in B labels intersect). Thus the missing even slice has codim k and these k adjacent odd slices total codim k: exact total deficit 2k. The alpha=H+2 A-fibers are just arbitrary pure W,B radial lines (A dim1). Since H>2(k-1), alpha>=2k and pure radials span the ambient, so choose enough radials to fill and the rest arbitrary. The old mixed state is full, with e(1)>0. This uses only actual coordinate pure points and actual radial lines.

The single remaining case k=5,d=1 (delta=3) has e(1)=0; instead use the attached seed at n0=2, B dimension6, r=31, alpha=10, beta=0. The exact actual integer tangent/fiber matrix is 384 rows by392 columns, rank384, determinant2 mod101. Its excess e(2)=8>0. Thus all specified k,d have a genuine base of positive excess.

Apply dual corner transfer 3b repeatedly at this base perfect gap delta0. Its conditions stay valid, e(n) increases by H and remains positive. Consequently this actual mixed upper state is full for every n>=n0.

### 4b. Pure upper by A splitting and dual axial extension

Let m=H-1. Split parent A into m coordinate blocks n_i differing by at most one, sum a, all >=n0. Place r_i=qn_i-1 actual full points in each; total qa-H+1. In each A-block i the full tangent matrix supplies r_i local full tangents and alpha_i=sum_{j!=i}r_j=q(a-n_i)-(H-2) A-directed fibers from other blocks. Exactly as in the large-gap proof, the actual tangent columns are distributed into these direct A slices, and outside W,B labels are free actual fiber labels for the individual child nonempty rank-open.

Start the mixed base of 4a at n=n_i and b=n_i+k-1. To reach the parent's b=a+delta, extend B by
t=a-n_i-d
steps, adding q A-fibers each time. This is nonnegative: a-n_i is a sum of m-1 other positive block dimensions, and m-1=H-2>=d for k>=5,d>=1. The final alpha=H+2+q(a-n_i-d)=q(a-n_i)-(H-2)=alpha_i, as required. The final column excess after the dual axial extensions is
e(n_i)-t=H n_i-2(k-1)-(a-n_i-d)=(H+1)n_i-a-C.
Write a=m p+s, 0<=s<m. This is nonnegative in every block if 2p-s-C>=0. In particular it holds if p>=ceil((H-2+C)/2) (since s<=H-2). Then the full mixed base transfers through all t steps with old excess positive at every step, or none if t=0; it remains full in the last step even when final excess equals zero. Thus each block fills. Its filling is a nonempty open in the whole actual parent point tuple (same free-label argument). All finitely many block opens meet simultaneously. The direct block span fills the parent ambient at the pure upper qa-H+1.

An explicit sufficient threshold is
a>=max( (H-1) max(n0,ceil((H-2+C)/2)), floor((H-1)C/2)+1, n_lower ),
where n_lower=p if d=2p and n_lower=p+2 if d=2p+1, the earlier audited lower seed threshold. This ensures the stable true critical ranks and both proofs. All ranks follow by deletion/addition. In particular for every k>=5 and delta=0 the equal-axis format is generically nondefective for all sufficiently large a, without a congruence restriction.

For k=2,3,4 small gaps use the separately established prior results (k2 delta0 is the classical defective equal-axis family, k3/4 prior all ranks for their small gap ranges). Together with the independently established perfect-gap family (delta=k-1) and the large-gap eventual theorem (delta>=k), this yields an eventual complete all-rank theorem for all fixed binary counts and all fixed gaps covered here. It does not claim the infinitely many small-width situations are closed as k,delta vary, and is not the full general AOP conjecture.

## 5. Exact finite evidence

The sole new finite seed is the k5,n2,base delta4, alpha10 state of 4a. Literal normalized integer full point labels and pure W,B A-fiber labels are supplied. The verifier constructs all actual tangent and A-direction columns, checks the 384x392 matrix, and independently re-evaluates an original 384-square selected minor modulo101 with nonzero determinant2. The finite-field nonzero minor implies characteristic-zero full spanning. The other bases are proved symbolically. No H3 or Lean was run.
