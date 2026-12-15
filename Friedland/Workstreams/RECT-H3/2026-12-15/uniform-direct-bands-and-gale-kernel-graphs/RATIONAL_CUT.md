# Jump-aware Gale cut bound via rational kernel maps

**M, structural only.** Work in the generic noncontained defect
setup with p<c. Use CUT_GROWTH.md at the current ledger to define
\[
 A_v=\langle F_1,\ldots,F_v\rangle,\quad
 T_v=\bigcap_{i>v}(P_i+A_v),\quad \tau_v=\dim T_v-v,
 \qquad 0\le v\le w-1.
\]
Write K=min{k≤a−1:k(L−k)≥r} for the **marked** rank cutoff of G56. Every nonzero marked value is in its genuine K_i, so has rank at least K. The proof also works with any weaker valid integer cutoff. If K≥2, then
\[
 \boxed{(K-1)r>aKv+K(a-K)-3\quad\Longrightarrow\quad \tau_v=0.}\tag{J1}
\]
When b≥2a one also has
\[
 (2K-1)r>bKv+K(a+b-2K)-3\quad\Longrightarrow\quad \tau_v=0.\tag{J2}
\]
For a≥4 and b≥a, J1 is unconditional on ranks of individual
matrix-valued rational curve specializations. The original CUT_GROWTH
rank-one displacement mechanism and its proof of increments 0 or 1
are used; no full auxiliary tangent submersion is needed. This is
not a proof of unrestricted H3.

## Rational curve and singly occurring poles

At any positive increment v, the original cut arguments give
nonzero x∈T_v not in A_v, and coefficient functions a_j on a common
P¹, each a_j a nonconstant fractional linear map for j=1,...,v:
\[
 G_i=x-\sum_{j=1}^v a_j(z_i)F_j\in P_i,\quad i>v,
\]
where the z_i are distinct and avoid the coefficient poles.
Let ℓ≤v be the number of distinct poles of the functions a_j,
including infinity, and τ the number of poles used by exactly
one function. Clear each distinct denominator factor once, giving
a homogeneous matrix polynomial F of degree ℓ. There is no
zero on a pole: the residue values there are sums of nonzero
scalar multiples of the corresponding independent F_j.
At a singleton pole for j, the value is a nonzero multiple
of F_j and separately singular at selected pair j.
Together with the r−v old labels this gives
\[
R_*=r-v+\tau\ \ge\ r-v+\max(0,2\ell-v)
\]
genuine marked pair singularities at distinct parameters.
Each eligible labeled subset is generic because all original
marked pairs were generic and there are finitely many subsets.
We have R_*≥3 by p<c and r>c. All these special matrix values
belong to the original annihilator W and have rank ≥K.

## Degree cost of rank-drop parameters

Let k'≥K be the normal rank of F on P¹. The matrix of k'×k'
minors is rank one generically. Factor it as common scalar
polynomial times two primitive vector polynomials: over the
rational function field a column gives a rank-one factorization,
and removing gcd from its polynomial coordinates forces every
remaining multiplier to be polynomial by unique factorization.
Remove the gcd from the other vector likewise. The primitive
projective vectors have no simultaneous zero and define the
left and right Plücker maps (hence kernel Grassmann maps) of
degrees d_A,d_B. Their total degree plus the scalar degree
is k'ℓ. At a parameter whose matrix rank is k_i<k', each
maximal minor vanishes there to order at least k'−k_i
(use a local invertible rank-k_i pivot and the Schur complement,
whose remaining entries vanish). If J marked parameters drop,
\[
 d_A+d_B\le k'\ell-\sum_{\text{marked jumps}}(k'-k_i)
 \le k'\ell-J.
\]
Only this inequality is needed; actual kernel spaces at jumps
can be bigger than the saturated limiting kernels, and we do
not assume the old x or y is in the latter at a jump.

## Kernel Grassmann incidences

A morphism P¹→Gr(a−k',a) of Plücker degree d_A has parameter
dimension a d_A+k'(a−k'). Indeed the tangent bundle of the
Grassmannian is globally generated, so its pullback to P¹
has H¹=0 and Riemann–Roch gives the indicated tangent dimension
(rank k'(a−k'), degree a d_A). Likewise for b,d_B.
The deformation space is H^0(f^*T) and the obstruction space H^1(f^*T); for P¹ the latter vanishes since the pullback is globally generated. Thus at least the required upper bound holds at every morphism in this degree stratum.
Allow marked parameter positions, fixing any three by PGL2
since they are distinct. For each of the R_*−J rank-regular
marked parameters, the freely varying first vector lies in a
codimension k' projective kernel. At jump labels impose no
condition on the first factor (this can only increase the
incidence dimension). Dominance of generic first labels yields
\[
(k'-1)R_*\le a d_A+k'(a-k')-3+k'J
 \le a k'\ell+k'(a-k')-3-(a-k')J .
\]
Thus the result holds even if all marked values have strictly
lower rank than the generic value. Project to both factor
vectors to obtain, analogously,
\[
(2k'-1)R_*
 \le b k'\ell+k'(a+b-2k')-3 +(2k'-b)J ,
\]
where a d_A+b d_B≤b(d_A+d_B). If b≥2a, the last term
is nonpositive. For b<2a one can retain the sharper
drop-weight sum and optimize over the possible normal/marked
ranks rather than use J2.

After division by k', the first factor 1−1/k' (respectively
2−1/k') increases with k', and the remaining integer RHS
a−k'−3/k' (respectively a+b−2k'−3/k') decreases for k'≥K≥2.
Use the worst k'=K. Finally
\[
(K-1)[r-v+\max(0,2\ell-v)]-aK\ell
\]
is decreasing for 0≤ℓ≤v (both slopes negative). The
worst endpoint is ℓ=v, corresponding to all possible
singleton poles. For J2 the same calculation with 2K−1,bK
holds since b≥2a. This proves no positive increment at v
under its gate, and monotonicity in v proves none earlier.
Since τ_0=0, J1/J2 follow.

## Consequence for actual contact movement

Let v0 be the largest e.g. among 0≤v≤w−1 satisfying J1/J2
or the earlier cut impossibility. Then the genuine cut
increment bound gives τ_(w−1)≤w−1−v0. The actual-label line
cut in CONTACT_CUTS therefore has
e≥max(2,s+1−(w−1−v0)), with equality e=s+1 if v0=w−1.
Use its exact movement estimate in the form
\[
 hm\ge(c-w)(H-m)+\nu+\sigma+(w-1)\Delta+(M_{e-1}-m),
\]
where M_j is the actual sum dimension of j contact spaces.
If s−(w−1−v0)≥H−m+1, their submodular lower bound gives
M_(e−1)=H, strengthening c−w to c−w+1 (with w−1 rather
than w on Δ). The coefficient codes and displacement tests
from CONTACT_CUTS may now use this sharper actual e.
This is not a direct contradiction for every residual profile.
