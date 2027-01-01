# Two binary factors and width gap two: all secant dimensions

Status: unconditional mathematical proof, characteristic zero, not yet formalized in Lean. The finite-field replay is an independent diagnostic of the displayed specialization, not the proof. No claim of priority in the literature.

## Theorem

Let K be an algebraically closed field of characteristic zero, b≥2 an integer, and X the Segre embedding of P(K²) × P(K²) × P(K^b) × P(K^{b+2}). For all integers r≥1,
\[
\dim \sigma_r(X) = \min\{r(2b+3),4b(b+2)\}-1.
\]
Thus both growing factors vary, with b+2−b=2, and the generic border rank is 2b+1.

Write N=4b(b+2), S=2b+3 for the ambient and affine tangent dimensions. Since 2bS=N−2b and (2b+1)S=N+3, only ranks 2b and 2b+1 need to be proved. Independent tangents remain independent upon taking a subset; a full tangent span stays full upon adding points. A nonzero maximal minor at any tuple gives the generic conclusion by Terracini's lemma.

## Lower rank 2b

Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, [Proposition 4.9](https://arxiv.org/pdf/math/0607191), gives 2b independent affine tangents spanning the space of format (2,2,b,b+1). Take a tuple of that format with this property whose 2b projected simple tensors in K²⊗K²⊗K^b are also linearly independent: the second property holds on a nonempty open (choose distinct coordinate tensors), and nonempty opens meet in the irreducible space of tuples. Embed the fourth factor K^{b+1} into K^{b+2}. The additional tangent columns lie on the new coordinate and are precisely those independent projected simple tensors tensored with that coordinate. Their rank is 2b and their span is disjoint from the old columns. The total is 4b(b+1)+2b=2bS.

An explicit base witness, independent of that reference, is also available. For C'=⟨f_1,…,f_b,g_0⟩, specialize b left points to e_L⊗u_i⊗f_i and b right points to e_R⊗q_i⊗(f_i+g_0), with u_i=(1,i/2)⊗e_i and q_i=(1,i)⊗e_i. The left core conormal calculation below with H=Kg_0 shows that the left block conormal is given by b free scalars before the right radial columns. Each right radial then kills one scalar by i−i/2≠0. On the right, put P_0=⟨q_i⟩ and W_0=⟨f_i+g_0⟩. Exactly as in the right-block calculation below, T_{q_i}+P_0=W and the remaining quotient is (W/P_0)⊗(C'/W_0). The b left radial columns fill it because u_i is a basis modulo P_0 and each f_i is congruent to −g_0 modulo W_0. This proves full rank in C'. Upon embedding in C'⊕Kg_1, the additional new-axis directions at these same points are the 2b independent D⊗A⊗B simple tensors e_L⊗u_i and e_R⊗q_i, each tensored with g_1. In particular this gives a direct exact witness for the lower rank, which the replay uses.

## Upper rank 2b+1: exact data

Write the factors as D,A,B,C, with D=⟨e_L,e_R⟩, A=K², B=⟨e_1,…,e_b⟩, and C=U⊕H with U=⟨f_1,…,f_b⟩ and H=⟨g_0,g_1⟩. Put p=⌊b/2⌋ and q=b−p, P={1,…,p}, Q={p+1,…,b}. Let ε=1/2, t_i=i, s_i=εt_i. Set d_i=0 on P, d_i=1 on Q, d_*=2; put h_j=g_0+d_jg_1, w_i=f_i+h_i, and w_*=h_*.

In W=A⊗B put
\[
 q_i=(1,t_i)\otimes e_i,\qquad q_*=(1,0)\otimes\sum_i e_i,\qquad u_i=(1,s_i)\otimes e_i.
\]
The b left points are e_L⊗u_i⊗f_i. The b+1 right points are (e_R+τλ_j e_L)⊗q_j⊗w_j, where λ_i=d_i and λ_*=0. The parameter τ ranges in K. We show their joint tangent matrix J(τ) generically has rank N. One can define J by concatenating all single-factor coordinate replacements, including redundant columns. The radial columns used below are then linear combinations of the replacement columns.

## Central fiber τ=0: the right component is full

The tangent span splits as an e_L block and an e_R block. In the right block, let P_0=⟨q_i,q_*⟩⊂W and W_0=⟨w_i,w_*⟩⊂C. Both have dimension b+1, by the distinct e_i/f_i coordinates and by t_i≠0/h_*≠0. The sum of the right **core** tangents (replacements in A,B,C) is exactly P_0⊗C + W⊗W_0. For this, replacing C gives P_0⊗C, and T_{q_j}+P_0=W for every j, where T_{q_j} is the affine tangent space to the two-factor Segre cone in W. For j=i≤b, T_{q_j} supplies the entire e_j row and slope t_j on each other row, while q_l gives slope t_l≠t_j on row l. For j=*, T_{q_*} supplies slope 0 on each row and q_l supplies slope t_l≠0. The reverse containment follows directly from the tangent formula.

The quotient of the right block by these columns is (W/P_0)⊗(C/W_0), and C/W_0 has dimension one. The left point D-axis replacements give u_i⊗f_i in this quotient. The images of u_i span W/P_0: after modulo q_i, they are (s_i−t_i)(0,1)⊗e_i, where s_i−t_i≠0. Each image of f_i in C/W_0 is nonzero because f_i≡−h_i and W_0∩H=Kh_*, and h_i is not proportional to h_*. Hence these extra columns fill the quotient, so the right block is full.

## Central fiber τ=0: exact left conormal

A left-block conormal F is a trilinear form F(x,e_i,z) on A×B×C. It vanishes on the b left core tangents. In a cell (i,j) involving f_j (j≤b), vanishing on the B-axis tangent at point j and the C-axis tangent at point i forces F((1,s_j),e_i,f_j)=F((1,s_i),e_i,f_j)=0. For i≠j the two slopes are distinct; for i=j the A-axis tangent gives both directions. Therefore F|_{A⊗B⊗U}=0. On H the C-axis tangent at i gives
\[
 F(x,e_i,z)=\det((1,s_i),x)\,\alpha_i(z_H)
\]
for α_i∈H*, where z_H denotes projection along U. The right point radial columns in the left block impose α_i(h_i)=0 (since t_i−s_i≠0), and hence α_i(z_0g_0+z_1g_1)=γ_i(−d_i z_0+z_1). The remaining right radial at * gives \(\sum_i(-s_i)(2-d_i)\gamma_i=0\). Set β_i=t_iγ_i. The left conormal is **exactly** the space with \(\sum_i(2-d_i)\beta_i=0\), of dimension b−1. Conversely the displayed forms satisfying this row annihilate all the columns just listed.

## First-order relations

For each ordinary index j, define
\[
 k_*^j=1,\qquad k_j^j=0,\qquad
 k_i^j=\frac{t_j}{t_i-t_j}\quad (i\ne j).
\]
Then v_j=∑_l k_l^j q_l belongs to T_{q_j}. Indeed for each row i≠j its two entries are \((1,0)+k_i^j(1,t_i)\), which have slope t_j in the sense of lying on K(1,t_j); row j is unrestricted in T_{q_j}. There is a kernel relation for J(0) obtained by taking the right-point-j core tangent v_j⊗w_j (combining A/B replacement columns) and subtracting ∑_l k_l^j of the right-point-l C-replacement with C-vector w_j. The derivative of this relation in J(τ), expressed in the left block, is
\[
  \sum_l (\lambda_j-\lambda_l)k_l^j q_l\otimes w_j.
\]
The relation uses fixed coefficients in the single-factor replacement columns for all τ, because only D was changed.

Evaluating its derivative on the central conormal F gives, in terms of β,
\[
 (1-\varepsilon)t_j\sum_{i\ne j}
      \frac{(d_j-d_i)^2}{t_i-t_j}\beta_i
 -\varepsilon d_j\sum_i(d_j-d_i)\beta_i .
\]
This follows by \(\det((1,s_i),(1,t_i))=(1-\varepsilon)t_i\) for ordinary columns and \(\det((1,s_i),(1,0))=-\varepsilon t_i\) for the star column; in both cases \(\alpha_i(h_j)=(d_j-d_i)\gamma_i\).

## The derivatives kill the entire conormal

Let F annihilate all derivatives above. For each j∈Q the equation is
\[
 (1-\varepsilon)t_j\sum_{i\in P}\frac{\beta_i}{t_i-t_j}
       -\varepsilon\sum_{i\in P}\beta_i=0.
\]
Set \(S_P=\sum_{i\in P}\beta_i\), \(D_P(z)=\prod_{i\in P}(z-t_i)\) and \(f_P(z)=\sum_{i\in P}\beta_i/(z-t_i)\). The polynomial \(H_P(z)=D_P(z)((1-\varepsilon)z f_P(z)+\varepsilon S_P)\) has degree ≤p with degree-p coefficient S_P and q distinct roots t_j (j∈Q). If q>p or S_P=0, it vanishes identically. If q=p and S_P≠0, then \(H_P(z)=S_P\prod_{j\in Q}(z-t_j)\); evaluating at 0 forces \(\varepsilon=\prod_{j\in Q}t_j/\prod_{i\in P}t_i\). This is a rational number >1 since every t_j in Q exceeds every t_i in P, contradicting ε=1/2 (the rational numbers embed in K). So \(H_P=0\); at each t_i the only possibly nonzero contribution is \((1-\varepsilon)t_i\beta_i\prod_{l\in P,l\ne i}(t_i-t_l)\), forcing β_i=0 on P.

The original star radial row now says \(\sum_{i\in Q}\beta_i=0\). For each j∈P the derivative row is \(\sum_{i\in Q}\beta_i/(t_i-t_j)=0\) after division by the nonzero factor (1−ε)t_j. The numerator \(D_Q(z)\sum_{i\in Q}\beta_i/(z-t_i)\) has degree at most q−2 by the star row, and has p≥q−1 distinct roots. It is zero (including q=1, where the star row already gives zero), and evaluation at each t_i forces all β_i=0 on Q as well.

## From first-order derivatives to a full tangent span

For a polynomial matrix J(τ), let J_0=J(0), k=rank J_0, and take the linear map \(\ker J_0\to\operatorname{coker}J_0\) induced by the first derivative. If this map is surjective then J(τ) has full row rank generically: constant row/column basis changes put J_0 into a k×k identity block with zeros elsewhere; the lower-right derivative block has full row rank by assumption. Choose a full-row-rank minor in that block and include the initial k pivots. Its determinant has nonzero coefficient of \(\tau^{\operatorname{codim}\operatorname{im} J_0}\), as also follows by the Schur complement using the invertible top-left block over K[[τ]]. Here the right conormal vanishes, and the computations show no nonzero left conormal annihilates the displayed derivative relations. The first derivative map is thus surjective, so J has full rank N for generic τ. This completes the proof.

## Scope / sources

- Algebraic proof over algebraically closed characteristic zero; ε, t_i, and d_i are rational. For each b one may use a rational τ off the finitely many zeros of the chosen minor. The replay tests finitely many b/τ in GF(1009), not the universal quantifier.
- Abo–Ottaviani–Peterson, [arXiv:math/0607191](https://arxiv.org/abs/math/0607191), Proposition 4.9 for the lower-rank base. Proposition 4.7 and Remark 4.8 concern the equal-width case and its exceptional rank; those results are not being asserted for a wider format.
- Catalisano–Geramita–Gimigliano, [arXiv:math/0609054](https://arxiv.org/abs/math/0609054), Theorem 2.4 for the distinct very unbalanced regime, Example 2.10 for the equal-width flattening obstruction. The theorem above is balanced; it does not settle arbitrary offsets c−b≥3.
- Lean follow-up: prove the one-variable numerator lemma and first-order full-rank criterion as separate linear-algebra lemmas; conventions use affine tangent dimensions. The explicit lower-rank base avoids importing Proposition 4.9 in a future Lean proof.
