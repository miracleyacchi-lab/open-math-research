# Actual two-binary square-core marked ranks at high owned populations N through N+floor((N-3)/3)

2027-01-01 JST. New physical high-density local theorem in genuine format (2,2,N,N) with ordinary marks and only the first two binary-axis auxiliary directions, both arbitrary aux counts. Not fusing first pair into a general width4 factor. New true middle-owner perturbation via cross extra marks and exact residual scalar pairing; no finite witness sweep. No assertion whole equal fourfactor AOP yet. Independent math audit requested.

## 1. Exact statement and labels

Let N>=3, 0<=d, N>=3d+3. Set t=N+d. Actual generic affine rank of format (2,2,N,N) with t ordinary marks, arbitrary u first-binary-axis auxiliary fibers and v second-binary-axis auxiliary fibers (no aux on either N core factor) equals
                 min(4 N², t*(2N+1)+2u+2v).
For d=0 this uses N matched ordinary marks. For d>0 mark extra d points at disjoint cross row-pair/column triples; ordinary owner count exceeds BOTH core dimensions. Thus actual high-density local marked rank, not previous independent-owned-core-count hypothesis. All constructions use genuine pure products in four actual factors.

Write U=X⊗Y where X,Y each dimension2. An actual pure first-owner pair p_i=x_i⊗y_i∈U, tangent of rank-one cone T_i=(X⊗y_i)+(x_i⊗Y) dim3. Its annihilator normal line N_i=ℓ_{x_i}⊗ℓ_{y_i} in U^*, with perpendicular nonzero linear forms. Choose all first-owner pairs generic (including extras): distinct x and y lines pairwise, every FOUR distinct p vectors independent (actual generic finite opens because Segre products span U, choose coordinate pure basis for any fixed four). Equivalently every <=4 independent when enough labels; all necessary finite conditions. For distinct i,j, ann(p_i,p_j) dim2: choose first-coordinate bases (x_i,x_j),(y_i,y_j), offdiagonal matrices remain. Contraction with a generic fixed nonzero y∈Y gives iso to X^*, or generic x gives iso to Y^*. More generally ann(p_i,p_j,p_k) line, distinct such lines for different third labels because every four independent. Normal N_i does not annihilate any p_j of distinct label (both factor lines distinct). These physical first-label facts used throughout.

A conormal is a matrix F of U^*-valued cells on two N core axes. A first-binary full auxiliary fiber at actual fixed Y vector y and pure core pair (a,b) imposes F(a,b)(·,y)=0 (two scalar conditions); second-binary analog F(a,b)(x,·)=0. Marks may have row/column sums as core vectors, still genuinely pure across actual factors. We show exact conormal elimination with initial rank2 aux increments, then one if odd, any ordered choice of the two auxiliary directions.

## 2. Exact ordinary conormal and extra-cross perturbations

Place N base ordinary pure marks p_i⊗e_i⊗z_i, matched distinct core coordinates i=1..N. Their genuine ordinary core A/B tangent arms impose scalar p_i contraction every cell in row/col i; at own dia cell p_i first-arm tangent T_i imposes full normal N_i. Thus base conormal independent cells:
  i≠j: F_ij ∈ ann(p_i,p_j) dimension2;
  i=j: F_ii ∈ N_i dimension1.
Actual rank base t=N exactly N(2N+1), since conormal dim2N²-N.

For each r=1..d choose mutually disjoint triples (i_r,k_r,j_r) of these N indices. Extra ordinary mark of new distinct first pair p^r_* (actual generic product) at core
                   a_r=e_{i_r}+e_{k_r}, b_r=z_{j_r}.
These are actual pure products with two supported row coords, not independent fictitious first tensors. Free index set F has N-3d>=3 labels.

Impose extra column scalar constraints first: for every special column j_r all F_{i,j_r} annihilate p^r_*. On each offdiag base plane evaluation nonzero by rank of actual three pairs, on diag N_{j_r} nonzero because different owner product. Thus rank d*N, remaining offdiag lines K_(i,j_r;r)=ann(p_i,p_{j_r},p^r_*) and diag zero.

Impose extra row-pair scalar constraints: for each r and column j require (F_{i_r,j}+F_{k_r,j})(p^r_*)=0. In own special j_r redundant because both cells already annihilate p^r_*. In ANY non-special column, each cell evaluation on p^r_* nonzero including any diag, so one independent relation in pair. In a different special col j_s (s≠r), the two cells are offdiag scalar lines ann(p_i,p_{j_s},p^s_*); p^r_* not in span of those three by actual any-four independence, so both evaluations nonzero, again one independent relation. Row pairs disjoint, so all these d*(N-1) constraints independent given preceding col constraints. In particular foreign special crossing pair leaves one scalar supported on both rows with both coefficient ratios nonzero.

Last extra first-axis tangent constraints: (F_{i_r,j_r}+F_{k_r,j_r}) annihilates T^r_* (dim3). At own crossing cells already scalar lines K_(i_r,j_r;r),K_(k_r,j_r;r), distinct by actual any-four independence. Their sum span ann(p_{j_r},p^r_*) dim2, whereas N^r_* does not annihilate p_{j_r} and hence not in that two-plane. Consequently requiring their sum lie N^r_* kills BOTH scalar coefficients. Exactly 2 more independent constraints per r, disjoint own crossings. All literal extra ordinary constraints accounted (core arms and two binary arms). Total extra rank d[N+(N-1)+2]=d(2N+1), raw exact. No generic rank assumption. Remaining actual conormal D0=4N²-(N+d)(2N+1)>0 under stated N bound.

## 3. Exact rank2 packing of original two-dimensional cells and row-pair groups

Use any assigned auxiliary type at each step (first binary X full fiber or second Y full fiber), choose its fixed other-axis vector generic.

For a row i NOT in any row pair and column j NOT among special columns j_r: original offdiag cell dim2, diag dim1 if i=j. Kill every such offdiag separately by one actual aux at (e_i,z_j), rank2 by ann(p_i,p_j) contraction iso. Free diag labels (indices outside all triples) retained as independent scalar lines N_i.

For each row pair r at non-special column j:
- if j is i_r or k_r, one diag dim1 and other offdiag dim2 subject to one scalar relation. Because p^r_* evaluation nonzero on diag line, projection to offdiag cell iso from group dim2. One aux at offdiag cell kills2 both cells (either type).
- otherwise both offdiag dim2 with one scalar relation -> group dim3. Projection onto i_r cell surjective (other cell p^r_* eval nonzero), so one aux at i_r cell kills2; remaining scalar at k_r cell, line ann(p_{k_r},p_j,p^r_*).
Thus each row r leaves N-d-2 independent scalar cells along row k_r, columns outside special set and its pair i_r,k_r. All other row-pair non-special cells zero. No coupling to other columns.

## 4. Special column scalar lines, row scalars, diag scalars

Each special col j_r now has possible scalars:
- unpaired rows i, excluding diag j_r zero: lines K_(i,j_r;r). Number N-2d-1.
- each different row pair s≠r, one coupled scalar on its two rows (both coefficients nonzero by §2). Choose representative row i_s; evaluating this row recovers its scalar line K_(i_s,j_r;r). Number d-1.
- own pair r both zero.
Thus total N-d-2 independent scalar modes in col j_r, each has a DISTINCT representative physical row and line in common 2D plane ann(p_{j_r},p^r_*), generic distinct by actual any-four independence. Any pair kills2 using actual aux with B-core col z_{j_r}, A-core row sum of the two representatives, because contraction on common plane iso plus two lines independent; if one/both modes coupled, zero representative coefficient forces whole corresponding mode zero. No leftover unselected coupling.

Similarly each row k_r's remaining N-d-2 scalar cells from §3 are distinct lines in common ann(p_{k_r},p^r_*); pair two with row e_{k_r}, col sum z_j+z_j', generic aux other vector, rank2. Original free diag N-3d scalar lines N_i pair by rows e_i+e_j and cols z_i+z_j; crossed offdiag cells already zero because free labels unpaired and non-special. Their distinct x/y perpendicular lines after generic fixed other-vector contraction independent, rank2 (same for either aux type).

All listed modes now independent except within each handled coupled scalar. Parities of N-d-2 and N-3d equal. If even, everything killed in rank2 marks. If odd, each of d residual row groups and d special col groups leaves one scalar, and free diagonals leave one. Choose distinct common free labels f,f' outside all triples (possible N-3d>=3). For each row r retain leftover scalar at (k_r,f), allowed non-special not its row pair. For each special col r retain leftover at (f',j_r), unpaired free representative. All other row/col scalars pair as above. Diags pair except one arbitrary leftover. Then pair residual row r WITH residual special col r using one actual aux
               core row e_{k_r}+e_{f'}, core col z_f+z_{j_r}.
Crossed cells (k_r,j_r) killed in own extra tangent §2, (f',f) offdiag killed in §3 (f≠f'). Desired two lines K_row=ann(p_{k_r},p_f,p^r_*) and K_col=ann(p_{f'},p_{j_r},p^r_*) have independent contractions for a GENERIC actual aux fixed other-axis vector, for either type. To verify this finite nonempty rank-open without assuming arbitrary matrix lines, fix generic actual p_{k_r},p_f,p^r_*,p_{j_r}, choose fixed other vector making K_row nonzero and contraction of ann(p_{j_r},p^r_*) iso. Vary actual PURE p_{f'}: its restrictions to that 2-plane span the dual (pure products span U), hence its generic annihilator lines there vary nontrivially and can avoid the single contraction direction of K_row. Every needed distinct-pair/any-four and contraction determinant condition nonempty on actual first product parameters; finite intersection across r and all shared labels f,f', plus all earlier rank conditions. Actual auxiliary vectors themselves free per mark; no simultaneous incompatible normalization. Thus pair each r in rank2, touches no other residual variables because only its four cells. Final free diagonal scalar killed by one aux either type. This completes full monomodal rank2 packing with last rank1 iff D0 odd. d=0 case direct old offdiag + diag pair, no extras.

## 5. All marked counts and actual rank conclusion

The construction sequence after actual ordinary rank t(2N+1) uses rank2 at each step until D0 exhausted (one final rank1 if odd). Every prescribed step works for EITHER aux direction independently (take a generic actual fixed other first vector; finite nonzero opens as above). For arbitrary u,v choose prefix of length min(u+v,ceil(D0/2)), with actual step types meeting available counts (if additional labels append arbitrary). Raw upper min(4N²,t*(2N+1)+2u+2v) is general tangent/fiber dimension. The actual pure labels constructed attain it for every u,v, so nonzero minor in true unrestricted product parameters gives generic equality. Ordinary extra points (a_r=e_i+e_k,b=z_j), pure first pairs and all auxiliary core pair sums stay actual fourfactor products, not fused 4D normal data. No Lean/paper submission, no arbitrary other-axis auxiliary profile covered. In particular N,N+1 and up to N+floor((N-3)/3) owner populations local exact at genuinely high density. Global near-equal ordinary fourfactor root still requires legitimate actual same/mixed inter-block connection; not claimed by this local theorem alone.
