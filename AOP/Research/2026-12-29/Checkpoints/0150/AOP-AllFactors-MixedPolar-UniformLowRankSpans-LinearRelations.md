# Generic mixed-polar uniform low-rank spans and the actual nonscalar fixed-velocity linear relations

Status: new mathematical proof, independent audit requested. This solves the linear-only rank-drop portion of the small-room fixed-velocity saturation argument, for arbitrary b under a broad explicit size gate, and is also an independently useful uniform generic mixed-quadratic restriction lemma. The quadratic-coefficient relations and subsequent nonlinear cubic saturation remain separate.

## 1. Uniform mixed-span lower bound, arbitrary a

Let V=⊕_i V_i have L coordinates, dimensions n_i≤h. Write Phi(X,Y) for the mixed-block coordinates of XY^T+YX^T, where X,Y are L×a matrices. Fix arbitrary rank-a X. Select a coordinate rows of X giving a basis of C^a; let d_i be the number selected from original block i, sum d_i=a. After a constant column GL_a transformation of X and inverse-transpose transformation of Y, those selected rows of X are the standard basis rows e_1,...,e_a. For each selected row, its Y has a coordinates. Mixed vanishing between selected rows in distinct blocks gives the independent equations Y_{αβ}+Y_{βα}=0 whenever their blocks differ. Thus the selected Y-row variables have at most a²−Σ_{i<j} d_i d_j free dimensions.

For an unselected row in block i, the mixed equations with selected rows in every other block determine all its Y coordinates corresponding to those other-block selected basis rows, from its fixed X row and the already chosen selected Y variables. At most its d_i same-block coordinates remain free; if d_i=0 they are all determined. We only impose a subset of all mixed equations, so this gives the uniform upper bound on the mixed derivative kernel
a²−Σ_{i<j}d_i d_j + Σ_i(n_i−d_i)d_i
= Σ_i n_i d_i + Σ_{i<j} d_i d_j
≤ a h + binom(a,2).
This is valid without any generic position assumption on X beyond rank a, including within-one-block ranks. In particular for a=2 the uniform bound is 2h+1.

For arbitrary a independent vectors x_1,...,x_a in V and arbitrary z-plane Z⊂V, the map Z^a→mixed monomial coefficient dual given by Σ_i mixed(x_i⊙z_i) is the restriction of the full Phi. Consequently the sum of the a mixed polar evaluation subspaces M_i=mixed(x_i⊙Z) has dimension at least
a z−a h−binom(a,2).       (MixedSpan)
All dimensions are affine/vector dimensions and the possible factor2 convention is irrelevant.

## 2. Uniform low-rank loci have small *linear spans* after a general mixed row projection

Let Q be a general r-tuple of mixed quadrics, interpreted as a row map on the mixed monomial space; H_Q(x)z=P_Q(x,z). For any z-plane Z let
D_ρ(Z)={x∈V : rank(H_Q(x)|_Z)≤ρ},    0≤ρ<r, d=r−ρ.
Fix a≤L. Assume the strict integer dimension gate
d [a(z−h)−binom(a,2)] > z(L−z)+aL+a dρ.       (SpanGate)
Then for a generic Q, uniformly for **every** z-plane Z, the linear span of D_ρ(Z) has dimension <a.

Indeed if not, choose a independent x_i∈D_ρ(Z). For each choose a d-dimensional λ-plane Λ_i⊂(C^r)^* annihilating the restricted image, so Q(M_i)⊂Λ_i^⊥. Select ordered independent complements M'_i⊂M_i to the intersection with the span of preceding M_j, giving independent direct sum of M'_i of dimension equal to dim Σ M_i. The row parameters Q on those independent spaces are arbitrary independent vectors in C^r. The annihilator restrictions on each M'_i thus give codimension d dim M'_i, and in total at least d [a(z−h)−binom(a,2)] by MixedSpan. The original conditions on all M_i only strengthen these restrictions. For the fixed auxiliary (Z,x_i,Λ_i) the fiber codim holds regardless of correlations. The auxiliary dimensions are z(L−z) for Z, ≤aL for the independent x_i, and a d(r−d)=a dρ for the Λ_i. Rank conditions are algebraic in finite Grassmann charts, and the projection of their incidence has dimension strictly below the full Q coefficient space under SpanGate. Its closure is proper. This proves the claimed open uniform Q condition, rather than a different generic Q per Z.

The same statement with only selected finite dimensions z is simultaneous by intersection of their open conditions. One may also allow an arbitrary fixed output quotient of codimension f by replacing the inner λ choices with d=(r−f)−ρ and counting the additional f(r−f) parameters for its annihilator; this variant is not needed below.

## 3. An actual fixed nonscalar sectional operator cannot make the shifted polar matrix too low rank at generic v

Let P be a rank-r sectional projection on V, any projection whatsoever, possibly correlated with Q. Its image E and kernel G have dimensions r and L−r. For the multiple-eigenvalue case, take P_a disjoint sectional projections from one actual joint B_i (a=1,...,b), and A=Σ_{a<b} e_a P_a with not all e_a zero. The omitted last summand has coefficient zero. Thus A has a zero-eigenvalue subspace Z0 containing the last summand and the actual K, and has some nonzero eigenvalue e with eigenspace Ze containing at least one active summand. Both dimensions ≥r, all such eigenspaces direct sums of the finitely many sectional summands and K (they depend only on which e_a equal which, not on their numerical values). Suppose SpanGate holds for all integer z≥r such dimensions, with a fixed a and 2(a−1)<L.

Consider the shifted polar row matrix
N(y,v)=H_Q(y)+H_Q(v) A.
If rank N≤ρ, on Z0 it restricts to H_Q(y), so y∈D_ρ(Z0). On Ze it restricts to H_Q(y+e v), so y+e v∈D_ρ(Ze). Hence v is in the sum of the two fixed spans of the low-rank loci, of dimension <2a−1 and strictly below L. For the actual fixed P_a, there are only finitely many possibilities for Z0,Ze. Generic v avoids all these sums. Thus **for generic v and every y and every nonzero chosen A**, rank N(y,v)>ρ. No independence of the P_a from Q was used (the SpanGate conclusion was uniform in every Z). In particular this covers b=2, where A is a scalar multiple of the first true sectional P.

## 4. Actual linear-only relations in the fixed-velocity nonscalar leading matrix

Use the genuine odd-axis two-extra star c=2b+1,b≥2, grouped actual first jets and Q as in the independently audited OneVelocityProjection theorem. Keep q=M−γ−t(L+c)−2,r=q+2,k=L−br,R=cq−2L≥0. Thus r=2k+4b+R+2, and r≤L/2. Fix a generic v and write the constant own-group space
F_v=H_Q(v)K1 + C Q(v) + Σ_{a<b} C H_Q(v)P_{1a}v,
of dimension k+b when the true leading E is independent. Optionally enlarge by any one fixed vector outside F_v; denote dimension f=k+b+α, α∈{0,1}. This enlarged vector may be arbitrarily correlated.

Modulo this constant space, the moving w columns consist of k+b linear polar columns H_Q(w)(K2+span(v,P_{2a}v:a<b)), b−1 further linear columns H_Q(v)P_{1a}w, and b quadratic columns Q(w),H_Q(w)P_{2a}w (a<b). The total is the genuine E-list minus constants, not a new geometry. Any relation in which every quadratic coefficient is zero has equation
N(y,v) w ∈ F_v,
where y ranges the fixed (k+b)-plane Y=K2+span(v,P_{2a}v:a<b), and A=Σ_{a<b} e_a P_{1a}.

First, for general Q a uniform rank bound rank H_Q(x)≥r−1 holds for every nonzero x. Indeed rank≤r−2 on a fixed x has determinant codim 2(e(x)−r+2) in Q rows, with mixed derivative rank e(x)=L on ≥3-block support, L−1 on two-block support, L−n_i on one-block support. Compare against projective support dimensions L−1,2h−1,h−1. Under r≤L/2,h≤L/12, each codim is strictly larger than the corresponding dimension, so the generic row plane avoids the bad incidence. All support strata finite. 

For e_a all zero, y must be nonzero; projectivize y (dimension k+b−1). The equation in w has rank≥r−1−f, so the union codim in w is at least
r−1−f−(k+b−1)=r−2k−2b−α=2b+R+2−α≥3.

For some e_a≠0, normalize one such coefficient to 1 (finitely many charts), leaving b−2 coefficient parameters. Fix them momentarily. As y varies in Y, the set rank N(y,v)≤r−2 is finite: it is closed affine determinantal, and any positive-dimensional component would meet the projective hyperplane at infinity in Y, where the homogenized minors become the minors of H_Q(y) and no nonzero rank≤r−2 point exists by the uniform polar bound. Thus after varying e this exceptional locus has dimension at most b−2. On its complement y contributes dimension ≤k+b, total k+2b−2 parameters and rank modulo F_v≥r−1−f. The corresponding w bad incidence codim ≥
r−1−f−(k+2b−2)=b+R+3−α≥4.
On the exceptional locus, choose ρ=k+2b+3. By §3, for generic v uniformly all y,e, raw rank N>ρ, hence modulo F_v its rank≥ρ+1−f=b+4−α. Subtracting the b−2 exceptional parameters gives codim≥6−α≥5. Thus **the entire linear-only relation locus has codim≥3 (indeed≥4 for b≥2,R≥0)** for generic fixed v, for any such α=0,1 constant quotient, including arbitrary correlated extra fixed vector. This is the exact needed portion of a possible reflexive rank-drop argument. The quadratic-coefficient relations are not covered by this proof.

## 5. Explicit size gates

Let 0≤R≤6, h≤L/(4c), c=2b+1≥5, L≥100c³. Take a=c² and ρ=k+2b+3. Then d=r−ρ=k+2b+R−1=(L+(b+1)R)/c−1, so d≥L/c−1, d≤L/c+3≤2L/c, and z−h−ρ≥d−h≥3L/(4c)−1 for every z≥r. Since L≥100c³, d≥(99/100)(L/c) and d−h≥(74/100)(L/c). Thus
a d(z−h−ρ)−d binom(a,2) ≥ (7326/10000)L²−c³L > (72/100)L².
But z(L−z)+aL≤L²/4+c²L≤(26/100)L², strictly smaller. Also 2(a−1)<L. These are the rearranged SpanGate inequalities, simultaneous for all r≤z≤L. More economical c5 and c7 gates can be derived directly from the explicit integer inequality; no such economy is needed for the uniform result.

Thus under explicit broad many-factor gates, the true linear-only relation degeneracies have small codimension for every odd chosen axis and every small room 0..6 in the known leading-rank domain. The remaining relation case is when one or more quadratic coefficients are nonzero (requiring genuine rank/fiber control of Q projected through a multieigenvalue A); only after it is solved can the reflexive cubic saturation and actual radial/skew proof be completed. No small-room full rank claim yet.