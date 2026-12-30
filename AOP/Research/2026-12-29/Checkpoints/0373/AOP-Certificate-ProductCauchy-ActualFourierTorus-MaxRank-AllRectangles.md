# Exact rectangular product-Cauchy max rank from actual Fourier torus strips

This proves the algebraic maximal-rank problem isolated in §5 of AOP-Certificate-CoordinateDegree-HHLL-SecondOrder-Actual-CauchyBlock.md. It is directly consumable by the actual second-order pure-coordinate transfer whenever its full row/col active-three labels can be specified consistently (in particular an empty union subgrid as in that source). It does NOT by itself remove the physical incidence obstruction from owner-containing grids or close arbitrary pure AOP.

## 1. The matrix and theorem

Fix positive integers h,l,k,m with h≤l and m≤k. Let v0∈C\{0,1}, c=1−v0, α=1/c, β=v0/c=α−1. Consider the matrix from h×k source columns (i,j), 0≤i<h,0≤j<k, to l×m target rows (r,t),0≤r<l,0≤t<m, with entries

    T_(r,t),(i,j) = X_(r,i) Y_(t,j) K(u_r,A_j),
    K(u,A)=1+v0/(c−Au).

The X and Y matrices are free scalar motions (in the physical application, selected genuine A/B mark velocities). The u and A are parameters of genuine projected active-three W labels, subject to the nonzero denominator requirements. Then T has generic rank min(hk,lm). No gcd or equal ratio/divisibility assumption.

It suffices to produce one complex specialization of its parameters attaining this exact rank. The only nontrivial case is h≤l,m≤k (one X direction tall and one Y direction wide). If instead h≤l,k≤m then independently choosing X injective and Y with independent columns already gives full column rank for any nonzero K: for each j, the h independent X columns multiplied by a nonsingular K diagonal are tensored with itsindependent Y column. Similarly for h≥l,k≥m there is full row rank by the dual argument. In the physical high-low cross application the remaining orientation h>l,m>k may exchange the physical A,B roles BEFORE constructing the active-three coefficient, thereby reducing to the proved main case; no symmetry of an arbitrary fixed K matrix in the original variables is assumed.

## 2. Fourier specialization gives an exact torus-resolvent restriction

Choose l-th roots z_r=exp(2πi r/l) and k-th roots w_j=exp(2πi j/k). Let λ be a sufficiently small nonzero real number. Set

    X_(r,i)=z_r^i,       Y_(t,j)=w_j^t,
    u_r=z_r^h,          A_j=λ c w_j^(−m).

Then no c−A_j u_r denominator vanishes (|λ|<1). The corresponding actual active-three labels in the prior proof have their required intermediate direct-sum ranks; V' and U'_r are independent because v0≠1. Values u_r or A_j may initially repeat, which is not forbidden for this witness; a nonzero maximal minor permits a further generic perturbation to distinct values when desired.

The exact expansion is

    K(u_r,A_j)=α+β Σ_(s≥1) λ^s z_r^(h s) w_j^(−m s).

The convergent series is simply the rational geometric expression, so no approximate rank assertion is involved. Apply invertible discrete Fourier row transformation in r and inverse-column Fourier transformation in j. We may include factors 1/l,1/k; they are harmless nonzero basis scalings. A term s≥0 survives at transformed row (R,t), transformed column (i,J), exactly when

    R ≡ i+h s (mod l),
    t ≡ J+m s (mod k),

with coefficient k_s, k_0=α and k_s=β λ^s for s≥1. This follows by the two finite Fourier orthogonality identities. Therefore the whole matrix is the restriction, to rows and columns specified below, of a SINGLE operator on the l×k cyclic torus:

    P e_(R,J) = e_(R+h mod l, J+m mod k),
    L = α I + β Σ_(s≥1) λ^s P^s
      = (I−λ P)^(-1)(α I−λ P).

The source strip is S={0≤R<h}×Z_k; the target strip is T0=Z_l×{0≤J<m}. Exact Fourier rank equals the rank of L restricted to source vectors supported on S and read only on T0. All rows/columns are distinct because h≤l,m≤k. This reduction works whether or not hk=lm, including nontrivial gcds and torus orbits.

## 3. Rotation counts and alternating input-only/output-only events

Follow any directed cycle of P. A point at coordinate R lies in S exactly when the step arriving from R−h mod l wraps across zero in the R coordinate, since the arriving coordinate is then in [0,h). Likewise a point lies in T0 exactly when arrival wraps in the J coordinate with step m mod k. The statement remains true h=l or m=k, when every step wraps in that coordinate.

Along any consecutive N points of the directed cycle, the number of S encounters is either floor(N h/l) or ceil(N h/l). Indeed it is a telescoping difference of integer parts of an unwrapped arithmetic progression of increment h in circumference l. The same count for T0 is floor/ceil(N m/k). These facts hold for intervals passing through the chosen cyclic starting point as well, by unwrapping for as many steps as required.

Suppose hk≤lm, or equivalently h/l≤m/k. For every consecutive interval of positions,

    #S − #T0 ≤ ceil(N h/l) − floor(N m/k) ≤ 1.

The final inequality is immediate for two ordered real numbers: ceil(x)−floor(y)≤1 when x≤y. Thus positions in S\T0 (source-only) cannot occur twice without an intervening position in T0\S (output-only). Any common S∩T0 position contributes zero to this signed difference, and hence cannot replace an output-only event in this conclusion. On a full P-cycle the two counts equal its cycle length times the respective densities exactly (the unwrapped totals are integer numbers of turns), so #T0≥#S on that cycle. Consequently if any source-only position exists there must be at least one output-only position, and from every source-only position forward the next source-only position is preceded by at least one output-only position. The same conclusion covers a cycle with a single source-only position (use a complete return around the cycle). We do NOT assume the counts are equal or that the two rotation step lengths coincide.

For hk≥lm the entire same argument applies with S,T0 exchanged and the direction of the cycle reversed: encounter counts in any reversed consecutive interval are the same as in the corresponding forward interval, and now #S≥#T0 on each cycle.

## 4. Exact kernel proof on each torus cycle

Assume hk≤lm. Let x supported on S and suppose its restricted output vanishes on T0. Put y=Lx and z=y−x. The defining rational operator gives the exact equation

    (I−λP) z = β x.

Thus at any position i along a P-cycle, with pred(i) its predecessor:
* outside S, z_i=λ z_pred(i);
* on S∩T0, y_i=0 and x_i=−z_i, hence α z_i=λ z_pred(i);
* on T0\S, x_i=0=y_i, so z_i=0 (and the outside-S recurrence remains);
* at S\T0, the equation permits a free z_i, with its x_i then uniquely determined because β≠0.

At every nonsource position the propagation coefficient (λ or λ/α) is nonzero. By §3 each source-only position's path of nonsource successors reaches an output-only zero before the next source-only position. This forces its free z_i=0, and all subsequent nonsource values on that path zero. Apply to every source-only position. If a cycle has none, all recurrence equations are homogeneous nonzero scalar propagation. A zero measurement already forces everything zero; even without such measurement the product of the full cycle multipliers is λ^length α^(−number of overlap positions), and is different from 1 for sufficiently small nonzero λ. There are finitely many cycles and α≠0, so choose one common λ to ensure this. Therefore z=0 everywhere. Then βx=(I−λP)z=0, giving x=0. This proves injectivity of the restricted matrix when hk≤lm.

When hk≥lm, transpose the full operator and restrict with the source and target transposed. P^T=P^(-1), so the same exact formula L^T=(I−λP^(-1))^(-1)(α I−λP^(-1)) holds. The source strip is now T0, target S, and §3's reversed-cycle counting proves that every transposed source-only position has a transposed output-only measurement before another. The same kernel proof yields injectivity of the transpose, i.e. surjectivity of the original restricted matrix.

In the equality case this gives invertible square matrix directly, not just some generic lower bound. It handles all remainders without integer group-rounding losses. Notice the constant coefficient α differing from the geometric coefficient β is important: it yields the genuine overlap relation α z_i=λ z_prev rather than free source and measurement roles that do not propagate. Replacing the actual K by a pure Cauchy kernel could fail.

All operations are exact linear identities over C. Powers of complex roots and finite Fourier transforms have exact algebraic values. Nonzero λ may be chosen, for example, sufficiently small positive rational so that |λ|<min(1,|α|) and the cycle products have modulus<1. No numerical rank scan is used.

## 5. Connection to physical cross transfer; precise residual

Use the old actual empty-HH-to-empty-LL Schur coefficient theorem (AOP-Certificate-CoordinateDegree-HHLL-SecondOrder-Actual-CauchyBlock.md). On an entirely empty union subgrid of selected high/low rows and high/low columns, the old physical graph owner mark sets in those rows and columns are disjoint. Thus their genuine W labels can be chosen with the common active-three model simultaneously: all high-row active spans U=span(e1,e2), all low-col active spans V'=span(e1+e2+e3); high-column active bases with parameter A_j, low-row active lines with parameter u_r; row/column outside pure basis lists complementary in the discarded coordinates. The actual projection lifts each active label to the physical 2×2 rectangle after a perturbation in the nonzero-minor open, and all relevant outside and active projection equations remain valid as proved in that source.

Then allow each high-row selected first active mark to move its A vector toward ALL selected low rows, with the scalar matrix X; likewise each high-column selected first active mark moves its B vector toward ALL selected low cols with scalar matrix Y. The second-order coefficient at each old HH kernel/new LL coker is exactly (2) of that source, multiplied by the corresponding X,Y entries, up to independent nonzero column scalar −A_j. The present theorem proves that the entire rectangular coefficient matrix has maximum rank at actual shared choices of these scalars and active parameters, not just each small group separately. The leading Schur minor gives the same genuine rank gain in the finite moved physical tangent family. Other old spaces cannot annul this chosen minor.

The decisive remaining issue is extending it from empty compatible subgrids to all owner-containing coordinate degree grids: the genuine W mark at an occupied edge belongs to both its row and its column. We cannot freely specify all row/column W labels independently in that situation; the required active-three bases may conflict. Nor do we yet have an actual concomitant repair of the owner-cell kernels and the O(a+b) critical rounding residual. Empty subgrids or disjoint component pairs can consume this theorem, but no extrapolation to generic arbitrary pure format is justified without those remaining steps.

This is a new exact algebraic transfer lemma, not a proof of the AOP conjecture or a Lean verification.