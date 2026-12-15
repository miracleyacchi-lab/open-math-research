# RECT-H3: remove the direct-sum bound by a Fourier matching

This independently extends case 3 of [coupled slices](../sliced-matching-transfer/PROOF.md): **drop (q+1)K≤C**. Under K≤min(B,C), 2≤s=B−K≤K, and q=ceil((K−1)/(s−1))≤A−1, the generic corank with AK full tangents and T optional extra first-axis arms is exactly A·max(0,F−J), including F>J. Here F−J=BC−r−K(B+C−2), and this expression is the elementary parameter-count lower bound for corank. The first-order quotient and official grid interpolation from that paper are unchanged. This is partial paper proof, not full H3 or Lean verification.

## 1. Give the unmatched edges priority

In the cyclic q-neighbor graph choose one matching offset, distinct from the other q−1 outgoing offsets at every donor. For each donor i and mark u, map cross coefficients a_t, t≠u, to the abstract unmatched targets
```
⊕_(h unmatched receiver of i) Y/(Y_h + C y_iu)
```
via their actual first-factor differences, as in the previous paper. This map is generically onto; see the explicit interpolation model below. Use a right-inverse basis and a kernel basis, separately for each u. Scale all matched edge coefficients by δ and leave unmatched edges at scale 1. Divide the kernel basis columns by δ before taking the limit δ→0. The right-inverse columns in the limit generate each whole unmatched rectangle modulo its own diagonal, independently as *abstract* edge targets; the projected rectangles need not be disjoint. The divided kernel columns contribute only to their matched receiver. For each receiver factor further by the unmatched rectangles, by setting aside the images of Z_h for its q−1 unmatched donors. Together with Z_j these span min(C,qK) dimensions generically. If n=C−qK≤0 the unmatched rectangles already suffice, because every donor's Y projections span Y/Y_j. In that case F−J≤K[(q−1)(s−1)−K]<0 using r≥(q+1)K. Otherwise let Z'' denote the remaining n-dimensional space. It is enough to control the matched donor and outside diagonals there.

For q=1 the assumptions force s=K. After killing the matched diagonal, the scaled crosses with distinct differences already give the whole matched rectangle; its projected dimension is K min(K,C−K). For C<2K that rectangle fills the entire remaining space. For C≥2K the q=1 matched rectangle has dimension K², contains exactly its K donor diagonals there, and remaining outside diagonals fill the residual dimension up to their number by generic rank-one cuts. This gives the claimed exact corank also when it is positive. Below assume q≥2, n>0. Put
```
e=q(s−1)−(K−1),   f=s−e,   K=(q−1)(s−1)+f,   2≤f≤s.
```

## 2. One matched neighbor: moment curves on actual shared factors

For a fixed matched pair i→j choose nonzero, distinct scalars x_t with distinct x_t^f. Order i's q−1 *other* outgoing receivers h=0,…,q−2. On each prescribe the quotient images of the independent y_it as
```
x_t^[h(s−1)] (1,x_t,…,x_t^(s−1)),
```
and use d_hi,t=x_t^f. A prescribed onto map from Y_i to C^s is realized by a K-dimensional kernel in Y: extend its kernel using an s-dimensional complement to Y_i in Y. For the matched receiver j prescribe instead y_it↦Y(x_t), with Y an arbitrary C^s-valued polynomial of degree <K, taking its evaluation matrix of rank s on an open set, and d_ji,t=x_t. These specializations concern a fixed matched pair only; they establish generic rank conditions that will be intersected.

Modulo the projected y_iu line, the unmatched linear equations on a_t are precisely equivalent to
```
Σ_(t≠u) a_t (x_t^f−x_u^f)(x_t−x_u) x_t^p = 0,
p=0,…,K−f−1.
```
Indeed the dual of a moment-curve line consists of polynomials of degree ≤s−1 vanishing at x_u; remove that linear factor and multiply by x^[h(s−1)]. The intervals of exponents are disjoint and consecutive. This Vandermonde system has full row rank, proving the claimed unmatched surjectivity. For Π(X)=∏_t(X−x_t) its nullspace has the f−1-dimensional form
```
a_t = P(x_t) / (Π'(x_t)(x_t^f−x_u^f)),    deg P≤f−2.
```
The Lagrange identity verifies this solution (degrees ≤K−2 after multiplying by Π' weights); dimension and independent evaluation give equality.

In the matched rectangle, adjoin the matched diagonal direction Y(x_u), already an allowed diagonal evaluation. The subspace on its z_iu coordinate is exactly
```
D_u = span {Y(ζ x_u) : ζ^f=1}.
```
To see this, the matched sums, modulo Y(x_u), are Σ_t Y(x_t)R(x_t)/Π'(x_t), with R(X)=P(X)(X−x_u)/(X^f−x_u^f); the extra t=u term is a multiple of the diagonal. The proper rational function R has arbitrary residues at the other f−1 roots ζx_u. For v off the x_t, Lagrange gives Σ_t Y(x_t)/(Π'(x_t)(x_t−v))=−Y(v)/Π(v). Those other roots are off all x_t by the distinct f-th powers. Therefore the residue directions are exactly the asserted evaluations. Discrete Fourier transform over ζ rewrites these as columns Y_l(X_u)=Σ_(p:l+fp<K) w_(l+fp) X_u^p, where X_u=x_u^f, l=0,…,f−1 and the w_p are the free vector coefficients of Y.

## 3. Exact rank of the matched rectangle

If n≥K, the matched z_iu are generically independent after projection. Each D_u has dimension f (arbitrary degree <K vector polynomials can interpolate at the f distinct evaluation points), and these finitely many generic rank conditions hold together. Thus the matched span has dimension Kf. For 0<n<K take the X_u to be the K distinct K-th roots and choose z_iu projected to Z'' with t-th coordinate X_u^floor(ts/f) for t=0,…,n−1. These coordinates can be lifted to the original Z with Z_i of dimension K; the dimension of the discarded space is qK≥K. Fourier transform over u, separately for each l. Index transformed columns by L=l+fp' in [0,Kf); index rows by ts+j for j=0,…,s−1. In row (t,j), column L is w_(p,j) if
```
p = (L−f floor(ts/f)) mod Kf
```
lies in [0,K), and zero otherwise. Here w_(p,j) is the j-th scalar component of w_p.

The leading M=min(sn,Kf) square has a nonzero determinant. Its ordered diagonal has p from 0 through at most s+f−2≤K−1 and has no modular wraps. Any wrapped entry in a permutation raises Σp by Kf per wrap compared with the diagonal, because the column and row sums are constant and shifts do not exceed Kf−1 on the selected rows. Among nonwrapped permutations, the diagonal uniquely minimizes Σ(p−β_j)^2 for fixed strictly increasing 0<β_0<…<β_(s−1)<1: this is strict rearrangement of the ordered column indices with the strictly increasing row starts f floor(ts/f)+β_j. Both objectives are additive in the scalar variables w_(p,j); hence a monomial with the diagonal weights cannot arise from any other permutation. The diagonal monomial is nonzero and cannot cancel. This proves the matched span has exact generic dimension min(sn,Kf). All rank conditions can be witnessed on open sets, so invertibility of a special polynomial evaluation matrix is not required at the same coefficient choice as the diagonal-monomial argument.

## 4. Finish all receivers, then the original H3 statement

After taking the matched span the remaining deficit is max(0,sn−Kf). There are r−(q+1)K outside diagonal labels, counting possible extra arms. Their generic projected rank-one products fill the deficit up to their number, and
```
r−(q+1)K − (sn−Kf) = J−F .
```
Their Y-projections are freely generic for this purpose: hold incident span data for the matched donor fixed, and vary bases in outside groups. Those group spans surject onto Y/Y_j in the generic pairwise-transverse open since 2K≥B, which intersects the established rank opens. Their Z-projections are free. Thus all receiver rank opens occur together in the original factor space. The limit therefore leaves exactly max(0,F−J) dimensions per receiver. For small nonzero δ this rank lower bound persists. The corresponding first-order minor gives at least that rank increment over the unperturbed image, and the parameter-count upper bound on rank gives equality. This is a symbolic argument; no random or finite-size rank test is needed for the theorem.

**Application to the official sorted H3 dimensions.** For either permutation (A,B,C)=(a,b,c) or (b,a,c), let K=floor(r/A), T=r−AK. The theorem now proves H3 whenever
```
r + K(B+C−2) ≥ BC .
```
No extra size condition is needed. To verify that assertion, use monotonicity in C and C<(A−1)(B−1) to obtain r≤(A−1)(B−1)+1. It follows K≤B−2 and K−1≤(A−1)(B−K−1), i.e. s≥2 and q≤A−1 whenever B<2K. If K=1, the displayed sufficient inequality itself gives the conclusion by case 1 of the earlier paper, because J=0 and F≤0 (whose proof allows K=1). If K=0, the inequality forces r≥BC and first-axis arms alone span. For K≥2 and B≥2K use the earlier single-neighbor case since C≥B. Otherwise use this theorem. In particular all strict H3 formats with r divisible by either a or b are covered: then the exact critical inequality r(A+B+C−2)≥ABC implies the displayed bound after division by A.

What is still open in this proof is the deficit created by rounding K down when the displayed bound fails along both short axes; neither divisibility nor the capacity feasibility of the unequal theorem is asserted generally. No change to H2, no Lean run, no official submission.
