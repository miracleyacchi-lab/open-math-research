# Arbitrary dense-extra star: exact common-site leading rank and all true radial repairs

Status: proposed general mathematical theorem, independent audit requested. This treats arbitrary j=c−1 and proves actual lower defect≤binom(j,2), repairing all j radial kernel directions. The remaining simultaneous skew rotations are not proved in this note. The j=2 completed theorem uses the separate critical-rotation proof. No inference of all AOP formats or arbitrary primitive slopes.

## 1. Setup and explicit gates

Choose vector axis c=j+1, j≥2, other Segre product Y with projective sum L, ambient M, largest block h. Include γ common pure-direction marks along this axis only (others zero). Suppose
q=M−γ−t(L+c)−j, r=q+j=L−k, k≥0,
R=cq−jL=L−c k−c j≥0, R<L+c.
Assume M≥(L+c)^5,t≥e3,h≤L/(j+2), and with f=max(k,h) impose f+jk+j²−1≤L−3. These are explicit sufficient size and relation-count conditions. If h≤k, the latter is automatic since f+jk+j²−1=L−R−j−1≤L−3 for j≥2; h>k can instead use sufficiently large L relative to j² and h.

For u=1,...,j define
D_u=(u−1)k+binom(u,2)+(u−1), m_u=r−D_u,
b_d=binom(L+d−1,d),b_0=1.
Impose the uniform cubic coefficient gates
m_u H3dim >
D_u m_u + kr + (u−1)L + Lr + r H2dim
+ (k+u−1)b_2 + L
+ max_{d=1,2,3}(b_d+m_u b_{3−d}),       (Rad_u)
where H2dim,H3dim are the allowed mixed quadratic/cubic dimensions. These are useful in many bounded-factor large-L formats for arbitrary fixed j (m_u≥L/c, while H3dim cubic and the right-hand side O_j(L³)). They are not assumed universally.

## 2. Genuine common-site joint quadratic/cubic data

Group t actual generic Y marks U_i in each basis slice e_i, i=0,...,j of the chosen axis; retain the γ generic common pure points P. Each grouped slice span A_i is its own t tangents plus all other (c−1)t pure lines and P, exact dimension M−r=γ+t(L+c), by the established stationary growth and generic simple-line argument. At u0∈U_0 the order≤3 osculating E3(u0)/T_u0 injects first modulo S_{U0} and then modulo S_{U0}+span(P); the stationary gap g−t≥M/(L+1)−M/(L+c)≥(L+c)^3 and t≥e3 give precisely the conditions of the original cubic argument. Varying the other (c−1)t genuine marks gives onto differential to the Grassmann span map in W/(S_{U0}+span(P)): each mark's tangent fills the quotient by A0 because r≤L. Thus the first annihilator's actual restricted Q,C tuple of r mixed quadrics and r mixed cubics is genuinely jointly general. For every other slice i, the first jet B_i:V_chart=C^L→C^r is surjective by the same t+1 tangents plus pure-lines argument at the common site u0. Write K_i=ker B_i, dim k. Their quadratic coefficient vectors H_i and right inverses s_i may correlate arbitrarily with Q,C; no joint genericity in these other blocks is required.

## 3. Uniform polar rank and full leading relation independence

Generic Q has all affine fibers dimension≤f=max(k,h), since the mixed monomial base is the union of original coordinate blocks and the expected other zero fiber has dimension≤k, then use projective infinity as before.

Set ρ=jk+j²+1. For positive R, a generic Q has uniform dQ_x rank≥ρ at all nonzero x. For fixed x the allowable mixed monomial differential rank e(x) is L on support≥3, L−1 on support2, L−n_i on support1. Rank≤ρ−1 determinantal codimension is
(r−ρ+1)(e−ρ+1)=(R+j)(e−jk−j²).
On support≥3 this equals (R+j)(k+j+R)≥L+j>L−1. On support2 it is ≥L−1>2h−1: express k+j+R=L/c+Rj/c, note the product minus (R+j) increases for R≥1 and evaluate R=1. On support1 its lower bound at R=1 is L+j−c n_i>n_i−1 by n_i≤L/(c+1), and monotonicity in R follows from the same formula L/c+Rj/c−n_i>0. Thus generic Q avoids all bad projective support incidences. For R=0 use slightly weaker uniform rank≥ρ−1: rank≤ρ−2 codimension (j+1)(e−jk−j²+1), giving L+c at support≥3, L at support2, ≥L+c−c n_i at support1, all strict. For either sign generic v has full rank r and hence at least ρ (joint nonempty open).

For arbitrary fixed K_i, consider the single relation equation
Σ_i P_Q(v_i,k_i) + Σ_{i≤ℓ} a_{iℓ} P_Q(v_i,v_ℓ)=0,
k_i∈K_i, scalar symmetric coefficients a (normalization a_ii absorbs the factor two). Projectivize the nonzero parameters. If scalar matrix nonzero, a scalar GL_j change of the v variables diagonalizes it and exhibits a nonzero squared term in one variable. Complete square there; fixing the other j−1 variables gives dimension≤f in that variable. The full incidence has dimension≤(j−1)L+f+jk+binom(j+1,2)−1≤jL−3 by the stated gate. If scalar matrix zero, at least one k_i is nonzero, so the linear equation in all v has rank≥ρ−1, and projective parameter dimension jk−1 gives incidence dimension≤jL−j²−1. This case is empty when k=0. Thus for generic actual velocities all listed polar-kernel and symmetric evaluation columns in the output E are independent, dim E=jk+binom(j+1,2). The same holds for any initial subset of velocities by omitting other parameters; true K_i remain fixed.

## 4. Actual star leading map and its exact skew/radial kernel

Add j actual points with chosen-axis vectors e_0+e_i, pure component p(ε,v_i) approaching u0, i=1,...,j. Their axis variations give j independent value lines in every slice for generic velocities (leading values Q(v_i) in slice0; B_ℓ(v_i) in slice ℓ≥1). Each linear map B_ℓ is surjective and r≥j; Q is nondegenerate, so simultaneous generic independence of these value lines holds. Normalize slice0 by ε², others by ε, and quotient each by the true normalized added value lines.

In the leading directional map, vanishing in active linear slice i requires δv_i∈K_i+span(v_1,...,v_j) (the latter independent modulo K_i). Vanishing in slice0 gives exactly the relation in §3 with symmetric coefficients from δv_i variations, modulo pure Q(v_i) lines. Thus its kernel consists precisely of the j own radials δv_i=v_i and the binom(j,2) independent skew rotations δv_i=v_ℓ, δv_ℓ=−v_i. Leading rank is jL−binom(j+1,2). For each actual radial, subtract twice its normalized value in slice0 and once in its active linear slice, then divide by ε, producing corrected residual
R_i(v_i)=C(v_i)−P_Q(v_i,s_i H_i(v_i)).
This is precisely the earlier true column operation for each active block; no new independent radial parameters have been added. Its class is checked in the output of Q modulo E after canceling the linear-block component via true leading directions. True pair skew residual T_{iℓ} has the identical earlier two-point formula with H_i,H_ℓ and v_i,v_ℓ; all other active slices get zero contribution. This identifies exactly the remaining higher-order obligations.

## 5. Fixing previous velocities: a reflexive constant quotient

Inductively suppose the first u−1 leading polar/symmetric columns and their u−1 corrected radial vectors are independent. Their span F is constant (when varying v=v_u) of dimension D_u specified above. Choose the previous velocities in generic high-differential-rank opens and with their classes independent modulo the current K_u; the latter is possible since r≥j and velocity choices generic. The remaining leading columns in C^r/F are:
k+u−1 linear columns H_Q(v)K_u and P_Q(v_i,v), i<u;
one quadratic Q(v).
Their rank-drop locus has codim≥3 in v. The nontrivial relation is
P_Q(v,k0+Σ_{i<u} a_i v_i)+bQ(v) ∈ F.
If b≠0 normalize and complete square, fixed parameters solutions dim≤f+D_u, with k+u−1 parameters. As D_u≤D_max=(j−1)k+j(j−1), total≤f+jk+j²−1≤L−3. If b=0 and current parameter nonzero, independence of previous velocities mod K_u makes x=k0+Σ a_i v_i nonzero. At rank≥ρ, rank modulo F ≥ρ−D_u≥ρ−D_max=k+j+1. With projective parameter dimension k+u−2, incidence≤L−3. In room zero low-rank parameters (rank≤ρ−1) are a proper projective subset, since at least one previous generic v_i is rank≥ρ; thus one parameter dimension is lost and rank can lose one, yielding same bound. When u=1 there are no previous velocities, but D_u=0 and the weaker ρ−1 already gives the required strict bound (if k=0 this case is empty). Hence the reduced column list is generically independent and the graded quotient is reflexive, by exactly the depth/localization lemma of the audited room-one theorem.

This argument actually permits ANY constant F of dimension≤D_max, satisfying the previous-velocity avoidance and rank conditions; it does not use independent choices of its generators. This may be useful when inserting some previous skew columns as well.

## 6. Uniform coefficient count inserts the new actual radial

The corrected radial R_u(v)=C(v)−H_Q(v)s_u H_u(v) is a cubic vector. In the constant quotient C^r/F of dimension m_u, test its class modulo the linear/quadratic list of §5. If it fails generically or on an irreducible divisor of their rank-good open, reflexivity gives the same exact polynomial representation
projected R_u = f0 V0 + Σ_{i=1}^{k+u−1} linear_column_i P_i + quadratic_column a
with 1≤d=deg f0≤3, V0 vector degree3−d, P_i quadrics, a linear form (identically zero class included by V0=0). This is identical to the proved reflexive divisor argument; homogeneous rank minors ensure homogeneous factors. The projection of genuinely general cubic tuple C to this constant quotient is surjective in coefficients for fixed aux data.

Treat F as an arbitrary D_u-plane (D_u m_u parameters), current K_u arbitrary kr parameters, previous velocities (u−1)L parameters, s_u arbitrary Lr and H_u arbitrary r H2dim. These enlarge all actual correlations. The polynomial representation dimension is bounded by (k+u−1)b_2+L+max_d(b_d+m_u b_{3−d}). Gate Rad_u makes the bad coefficient incidence image closure strictly proper in the C space, uniformly over all such aux data, in finite Grassmann charts. Hence for general Q,C and every admissible fixed F/previous velocities, moving v has generic independent radial class and no divisor failure. This proves the induction for each u through j within the genuine common-site data; choose generic velocity tuples successively, preserving simultaneous nonempty opens. There is no claim of independent skew repair.

## 7. Actual rank conclusion

All j true radial repairs are independent modulo the complete leading E. At the original actual ε paths, retain independent  jL−binom(j+1,2) leading direction columns and j normalized radial kernel columns. Their combined limit stays independent, so an actual nonzero ε gives true lower affine tangent dimension at least
cγ+(ct+j)(L+c)−binom(j,2).
Thus the only possible defect is the number of pairwise skew rotations, now for arbitrary j=c−1. The adjacent upper grouped rank c(t+1) fills since M−γ=t(L+c)+r with r≤L<L+c. This is a general multi-shared geometry result, not merely block consumption or separate marginal jets. For pure states primitive gcd divisibility exceeding binom(j,2) gives full lower closure, but no such divisibility is presumed in mixed states. The simultaneous rotation repair for j≥3, including primitive small-room (4,3), remains the central open obligation.
