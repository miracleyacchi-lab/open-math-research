# Universal affine distinguished-star Loewner square by paired punctured duality

Exact characteristic-zero symbolic lemma. Motivated by odd mixed bipartite full-square construction: the cube coefficient uses b_s rather than b_s−b_a, with core b_0=0, hence a genuine vector DIFFERENCE on one distinguished target. This note gives the algebraic bridge; physical same-ruling cube nonvanishing is separate.

## 1. Two induction systems

Ordinary source j, target i with independent scalar coords (a_l,λ_l) have nonzero D_ij=(a_j−a_i)/(λ_j−λ_i). A special label's incident coefficients are instead prescribed nonzero rational functions of the opposite ordinary label's own scalar pair, allowed different per label, and arbitrary fixed common constants. As in AOP-Mixed-Bipartite-Private-Star-Loewner-All-Even-H.md, private dependence is essential to induction. Every ordinary cross coefficient must be finite nonzero; the special coefficient at the single special/designated intersection can be any nonzero placeholder because it never affects the pertinent equations. The designated ordinary label's scalar pair may be held fixed at ANY finite pair; no clustering ever moves it. All other scalar coords generic unrestricted. Frames p_j∈C^w, b_i∈(C^w)^* are freely chosen; labels on each side always n.

System A(n,w), 1≤w<n: one special TARGET *, one designated ordinary SOURCE 0. All ordinary target outputs are y_i=Σ_j D_ij p_j b_i(X_j), X_j∈C^w. Special target output is
 y_* = Σ_j g_j (p_j−p_0) b_*(X_j).
Thus source0 term identically zero. Want injective square rank n w. Special covector b_* may be prescribed nonzero by common GL(w) change as ordinary frame freedom.

System P(n,w), 1≤w≤n: one special SOURCE *, one designated ordinary TARGET 0. Same usual outputs y_i=Σ_j D_ij p_j b_i(X_j) including special-source coefficient g_i. Impose on special source the single constraint ℓ(X_*)=0 where ℓ=Σ_i b_i (nonzero). All ordinary target outputs required zero except designated target0, where only class y_0 mod span(p_*) matters (p_*≠0). Thus source and target actual spaces both dimension n w−1. Want injectivity. Nonzero determinant defined on rational charts for this constraint and quotient, and equivalent maximal rank expressed by their augmentations. Generic frame conditions P=(p_j) full row rank, B=(b_i) full column rank are allowed. Require ℓ≠0 and p_*≠0 explicitly, both generic.

## 2. Kernel duality A(n,w) ↔ P(n,n−w)

Strict w<n. Let P have columns p_j and B rows b_i and both rank w. Assume sum functional σ=(1,...,1) is nonzero on ker P (generic). Shifted matrix P′=P−p_0 σ. Then
 ker P′ = (ker P ∩ ker σ) ⊕ span(e_0).
Indeed P′v=0 iff P(v−e_0 σ(v))=0, the vector in parentheses has sum zero, decomposition unique because σ(e_0)=1. It follows rank P′=w. Choose Z matrix basis of ker P, rows z_j∈(C^{n−w})^*; Q basis of ker B^T rows q_i∈C^{n−w}. The sum ℓ=Σ_j z_j is nonzero. Let M=XB^T. Ordinary target output zero iff diag(D_ij) M_{·i}=Z u_i uniquely. Special target zero iff diag(g_j) M_{·*}=Z u_* + c e_0 uniquely with ℓ(u_*)=0 and c scalar, by kernel decomposition. Let E=1/D (and 1/g on special edges). Thus M entries equal E_ij z_j(u_i) except additional c E_*0 at (0,*). Row constraint M Q=0 yields dual output
 Σ_i E_ij q_i z_j(u_i) = 0 for j≠0,
 Σ_i E_i0 q_i z_0(u_i) + c E_*0 q_* =0 for j=0.
Project at designated j=0 modulo span(q_*), assume q_*≠0 generic. This eliminates c uniquely. Hence dual P system of width n−w, source special * restricted ℓ, output at designated target0 modulo q_*. Every dual kernel solution reconstructs c,M,then unique X because B full column rank. Conversely every A kernel yields such dual. Exact linear bijection; square injectivity equivalent although ambient system dimensions differ by1.

Obtain original P,B annihilator bases from a full-rank dual witness with Z,Q full frames; ℓ≠0, q_*≠0 already part of P system. Ordinary coefficient reciprocity swaps numerator/denominator coordinate roles and transposes sides, and special coefficients remain nonzero private functions. Designated scalar pair remains fixed, only swap roles a↔λ.

## 3. Kernel duality P(n,w) ↔ A(n,n−w)

Strict w<n. P,B full rank as above, p_*≠0, ℓ=Σ_i b_i≠0. Let Z basis ker P rows z_j, Q basis ker B^T rows q_i. M=XB^T. Ordinary targets zero except target0 allowed span p_* means
 M_{ji}=E_ij z_j(u_i)
 for all except possible additional c at entry (*,0) (we absorb factor E_0* in arbitrary c). Uniqueness from p_*≠0; given allowed output y_0=α p_*, subtract α e_* from its scaled column before expressing in ker P. Special-source condition ℓ(X_*)=0 is EXACTLY Σ_i M_*i=0, so
 c=−Σ_i E_i* z_*(u_i).
Each ordinary source row of M Q=0 gives usual reciprocal dual cross. Special row becomes
 Σ_i E_i* (q_i−q_0) z_*(u_i)=0.
This is precisely A(n,n−w), designated source0 and special target* (covector z_*). Every dual A kernel reconstructs c and M with row constraints then unique X; actual P conditions follow. Conversely as derived. To lift dual A witness, impose both dual frames full rank and e_* not in span Z, ones vector not in span Q (generic nonempty open conditions on frames). Then choose original P,B as annihilator bases; those conditions are exactly p_*≠0 and ℓ≠0. All frame opens coexist with rank determinant open, no arbitrary normalization substitutions.

## 4. Paired induction and finite clustering

Induct on n, then w, treating P before A at equality of n,w. Keep every designated label and special label inside the remainder in every split, so no scalar pair of designated label moved; scalar pair swaps on duality only.

P(n,n) direct: choose source p_j a basis and target b_i a basis. For each nonspecial source all b_i(X_j)=0 from ordinary full outputs and designated output modulo p_* (still independent all nonspecial p_j). Thus X_j=0. Special source all b_i(X_*)=0 for i≠0 from full outputs and ℓ(X_*)=Σ_i b_i(X_*)=0 gives last b_0(X_*)=0. Therefore X_*=0. Any finite nonzero scalar array sufficient. (At n=w=1, actual dimension0, valid.)

If P n≥2w and n>w, peel w ordinary source labels excluding special and w ordinary target labels excluding designated0, possible n−1≥w. Keep induction witness P(n−w,w) on remaining labels and private coefficients. Let ℓ_rem=Σ_remaining b_i nonzero. Choose peeled target b_i as a basis with sum EXACTLY ℓ_rem. Such a basis exists by an invertible linear map taking sum of standard coordinate covectors (nonzero) to ℓ_rem. Then ℓ_total=2ℓ_rem, so special-source constraint unchanged. The target0 quotient by p_* also unchanged. Choose peeled p_j a basis. Assign peeled λ_l=L+ε μ_l with distinct μ and choose own generic distinct numerators a_l. Generic L avoids all remaining denominator values (including designated fixed), and own special functions finite at these (a_l,L); the finitely many private denominator polynomials permit such choice. Multiply all peeled TARGET rows by ε. Internal peeled block limits to direct full ordinary square, across to remaining columns zero, remaining-target vs peeled-source finite, residual P block fixed independent of peeled parameters and full by induction. Thus invertible limit in fixed dimension nw−1 and rank at finite ε. If P w<n<2w, dual A width n−w<w by §3, previously proved. This completes P entry for current n,w.

A n>2w: same peel w ordinary source labels excluding designated0 and w ordinary target labels excluding special, remainder n−w>w so A applicable. Shift vector p0 retained, and full residual A block unchanged given private coefficients. Choose peeled p,b bases and cluster as above; special-target vs peeled-source coefficients g_j(p_j−p0) regular, hence lower triangular limit with direct full and full A remainder. If w<n≤2w, use dual P width n−w≤w via §2; strict inequality smaller width, equality P(n,w) was already established by its n≥2w peeling case. No circular dependence. This proves both systems exactly. Frames may be made generically full with the extra nonzero conditions needed for duality, because each actual rank witness gives a nonempty Zariski-open minor condition on irreducible affine generic frame parameters (with punctured constraint represented rationally when ℓ,p_* nonzero). All ordinary scalar difference and special private-domain opens maintained.

## 5. Intended odd bipartite geometric application (conditional on same-ruling C_s nonzero)

For h=2n+1, 1≤t≤n, groups I of n+1 ordinary lines containing core h and J of n ordinary lines. Same physical ruled incidence as earlier even h case. I-tail target block excludes core, so has n targets on n sources J and true ordinary Loewner cross rank using convenient b_i=c for all tails in I and freely varying b_s−c for J. This is one nonempty determinant open on actual b_h=0.

For remaining J-tail and cube targets on n+1 sources I, choose b_i=c for targets in J; ordinary source frame p_s=b_s−c is free for all I including p_h=−c, since c free and b_h=0. Cube row at s∈I has coefficient C_s b_s=C_s(p_s−p_h), source h exactly zero. So this is A(n+1,t), provided each noncore source same-ruling cube C_s (after separated source scalings) is a nonzero private rational function depending only its own ruling coord, shared fixed core h,mixed,p constants. Its special covector all ones fixed nonzero matched by common GL(t). That exact geometric nonvanishing on the same-ruling incidence family remains a separate finite/symbolic witness obligation; opposite-ruling cube witnesses alone do not imply it. If established, A gives nonempty determinant open on actual b_h=0 and can intersect first ordinary block rank open. Solve J-source from I-tail rows, then I-source from J-tail+cube. All physical finite restoration and effective-type/common-scalar gates unchanged. No odd full mixed claim until this geometry checked.
