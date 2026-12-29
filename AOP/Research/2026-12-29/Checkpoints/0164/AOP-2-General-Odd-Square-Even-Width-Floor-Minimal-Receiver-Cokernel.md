# Odd square even-width floor: unconditional minimal receiver via explicit polynomial row cokernel
30 December 2026 JST. Candidate independent audit requested. Removes receiver independence seed from odd-square paired-graph floor. All a=2s+1≥7, even b=c=2m sufficiently large. Both s parities proved. Uses true paired donor leakage formula of AOP-2-General-Odd-Square-Paired-Graph-Donor-Unconditional-Ceiling.md §1 only, not its pair-deletion graph or conditional seed. Earlier compact pair-hole preliminary discarded (μ=λ would force actual projected receiver marks to overlap leakage); here μ=λ² and explicit actual rank controls. No claim odd widths/a=3,5 or entire AOP.

## 1. Minimal receiver sizes, actual donor quotient and true leakage

a=2s+1, s≥3. Eventual floor correction K=s² of baseline a m, since expected ratio a b²/(a+2b−2)=a m−D_b at b=2m, D_b→s²−1/4, ceil D_b eventually K. Choose
- s even≥4: receiver long dims b₀=c₀=s=2L₀, L₀=s/2, retained actual n=a L₀−K=s/2.
- s odd≥3: b₀=c₀=s+1=2L₀, L₀=(s+1)/2, n=a L₀−K=(3s+1)/2.
Augment receiver to aL₀ marks (K fictitious), actual receiver n only. Each donor width2×2 has a marks with x_i=e_i (any A basis for computation), y_i=(1,λ_i), z_i=(1,μ_i), distinct slopes. Diagonal full and interdonor crosses generically full by actual graph commutator argument in previous note §1. All actual donor B,C external tilts shared w_j^B∈B₀,w_j^C∈C₀. For local A row i relation t_j (j≠i, Σ t=0, dim a−2), true normalized first-order leakage after modulo donor radial arms identified with A⊗B₀⊕A⊗C₀:
  e_i⊗Σ_{j≠i} t_j(w_j^B−w_i^B)/(λ_j−λ_i),
  e_i⊗Σ_{j≠i} t_j(w_j^C−w_i^C)/(μ_j−μ_i).
Derivation exact previous §1: true relation Σ α_j first arm at j (direction e_i) minus own B/C arms at i, α_j=t_j/[(λ_j−λ_i)(μ_j−μ_i)]; expansion, divide η, modulo donor radial graph. Actual receiver mark x⊗y⊗z contributes after donor graph quotient four vectors:
  x⊗y, Mx⊗y in B part,  x⊗z,Lx⊗z in C part,
where M=diag μ_i,L=diag λ_i (same donor A basis). These are actual projected C/B arms respectively, not arbitrary subspace directions. Need local leakage map injective and projected receiver actual 4n vectors independent modulo its image.

We will prescribe ONE shared actual w set across all donor rows via evaluation of explicit monomial spaces. Choose positive, distinct λ_i, set μ_i=λ_i² (distinct, NOT affine/equal). Denote polynomial variable z̃ (distinguish receiver C vector z). Each receiver B coordinate labeled by a monomial p(z̃) below, set (w_j^B)_p=p(λ_j). Similarly C coordinates with polynomials q. Thus actual shared w same for every row. A dual functional (u∈Bpolynomials,v∈Cpolynomials) annihilates local relation leakage at donor row i iff coefficients
  (u(λ_j)−u(λ_i))/(λ_j−λ_i)+(v(λ_j)−v(λ_i))/(λ_j²−λ_i²)
are constant γ for j≠i (annihilator of sum-zero t). Multiply denominators to obtain
  (z̃+λ_i)u(z̃)+v(z̃) = γ z̃²+u(λ_i) z̃ + const
at all λ_j, including j=i automatically after rearrangement. For monomial degrees below both sides deg≤2s=a−1; a distinct values imply exact polynomial identity. Conversely identity yields actual left-null condition; constant as needed from evaluating λ_i. Since u starts at degree≥2, v at≥1, const must0. This computes complete row cokernel, no generic-rank heuristic.

## 2. s even: exact one-dimensional cokernel and actual receiver images
For s even≥4, b₀=s. Choose
  B polynomials span z̃²,z̃³,...,z̃^{s+1} (s coords)
  C polynomials span z̃, z̃^{s+2},...,z̃^{2s} (1+s−1=s coords).
Write u_d coeff. Identity degrees3..s+1 gives recurrence u_{d−1}+λ_i u_d=0 for d=3,...,s+1. Higher terms cancel by v: v_{s+2}=−u_{s+1}, higher high coefficients zero. Degree2 defines γ=λ_i u_2. Degree1 requires v_1=u(λ_i). One free u_{s+1}; all u_d=(-λ_i)^{s+1−d}u_{s+1}. Evaluation u(λ_i)=λ_i^{s+1}u_{s+1} Σ_{k=0}^{s−1}(-1)^k=0 since s even. Thus v_1=0. These coefficients satisfy identity (const0), and there are no other solutions. Row cokernel EXACT dim1, local leakage rank 2b₀−1=2s−1=a−2, injective. Normalize left-null u_{s+1}=1.

Quotient by full local leakage direct over A rows i, each scalar coordinate per row evaluated via that left-null. Choose receiver actual mark y equal B-coordinate basis for monomial degree s−1 (≥3), z equal C-coordinate basis for degree s+2. Then left-null evaluates y as λ_i², z as −1. The four projected actual arm vectors in A row scalar quotient have respective coefficients x_i times
  λ_i², μ_i λ_i²=λ_i⁴, −1, −λ_i.
Take n=s/2 such marks with A vectors x supported on disjoint FOUR-index sets, all components nonzero, covering 4n=2s=a−1 distinct rows. In each quartet, four columns independent because monomial evaluation exponents 0,1,2,4 at four distinct positive λ independent (generalized Vandermonde). Elementary proof for any increasing nonnegative exponents: nonzero k-term real polynomial has at most k−1 distinct positive roots by dividing by its smallest monomial and applying Rolle inductively to derivative with ≤k−1 terms; base constant. Matrix real ⇒ if complex coefficients gave dependence, real or imaginary nonzero dependence. Thus full projected actual arm rank 4n=a−1 in donor residual quotient dimension a, leaving precisely1. This is a literal actual shared y,z witness for all receiver marks, no independent abstract row assignments.

## 3. s odd: exact three-dimensional cokernel and structured actual rank witness
For s odd≥3, b₀=s+1. Choose
  B span z̃²,z̃³,...,z̃^{s+2} (s+1 coords)
  C span z̃, z̃^{s+1},...,z̃^{2s} (1+s=s+1 coords).
Identity maximum degree s+3≤2s. Degrees3..s impose u_{d−1}+λ_i u_d=0 for d=3,...,s, so free u_s,u_{s+1},u_{s+2}; lower u_d=(-λ_i)^{s−d}u_s. Degree2 defines γ=λ_i u_2. Higher v cancel:
  v_{s+1}=−u_s−λ_i u_{s+1},
  v_{s+2}=−u_{s+1}−λ_i u_{s+2},
  v_{s+3}=−u_{s+2},
  all other high v zero.
Degree1 v_1=u(λ_i)=λ_i^{s+1}u_{s+1}+λ_i^{s+2}u_{s+2}, because alternating lower block length s−1 even cancels. No additional equations, const0. Thus exact row cokernel dim3, local leakage rank 2(s+1)−3=2s−1=a−2 injective. Identify each A row quotient C³ by pairings with free coefficient basis (u_s,u_{s+1},u_{s+2}), standard vectors E₁,E₂,E₃. Specific actual receiver coordinate basis values:
  B y_{s+1} → E₂, y_{s+2} → E₃;
  C z_{s+1} → (−1,−λ_i,0),
    z_1 → (0,λ_i^{s+1},λ_i^{s+2}).
Indices are polynomial degree labels, not λ values. All row dependence computed from same shared w evaluations.

Construct n=(3s+1)/2 receiver marks in three stages:
(1) s marks x supported on disjoint PAIRS of A indices, cover all but one exceptional index i*. On each use y=y_{s+1}, z=z_{s+1}, x both components nonzero. Actual four projected vectors: two B along E₂ at those two rows with differing μ_i (independent separate row E₂ directions); two C along (−1,−λ_i,0) with differing λ_i (independent separate row C directions). Per row E₂ and C direction span E₁,E₂. Thus all 4s projected vectors independent, leave scalar E₃ at each paired row, and full C³ at i*. 
(2) Of regular 2s rows, choose (s−1)/2 disjoint FOUR groups covering 2s−2, leave two distinct regular i,j. One mark per quartet, x all four components nonzero, y=y_{s+2}, z=z_1. In quotient by stage(1), images at these rows are scalar coefficients x_i times 1,λ_i²,λ_i^{s+2},λ_i^{s+3}. Distinct exponents, positive distinct λ, independent by generalized Vandermonde as §2. Thus each mark adds four independent vectors, disjoint supports. 
(3) Last mark x supported {i,j,i*}, all three components nonzero, y=y_{s+2},z=z_1. Remaining quotient dim5 (one each at i,j, full C³ at i*). At i*, B E₃ and C(0,λ_*^{s+1},λ_*^{s+2}) independent since λ_*>0. A putative relation among four arm columns, B coefficients p,q and C coefficients u,v, must at i* satisfy p+q μ_*=0, u+v λ_*=0. Then regular i,j equations
   q(λ_i²−λ_*²)+v λ_i^{s+2}(λ_i−λ_*)=0,
   q(λ_j²−λ_*²)+v λ_j^{s+2}(λ_j−λ_*)=0 .
Divide by nonzero λ_i−λ_*, λ_j−λ_*. Ratios (λ+λ_*)/λ^{s+2} strictly decreasing for positive λ (derivative negative), so coefficient 2×2 invertible for distinct λ_i,λ_j. Hence q=v=p=u=0, full rank4. 
Total n=s+(s−1)/2+1, all 4n=6s+2=3a−1 actual projected arm vectors independent modulo leakage of dimension a(a−2), leaving one quotient dimension. Construction valid s=3 (s+3=2s exactly) and every larger odd s. No shared-factor inconsistency: all actual marks y,z explicitly chosen, disjoint A supports except permitted stage(3), each projection calculated on true row cokernel.

## 4. Generic receiver independence and augmentation, common rank opens
At these minimal receiver n values, actual receiver tangent independence is a separate nonempty open on unrestricted actual factor tuples of dim (a,b₀,b₀). n≤a and n−1≤(b₀−1)^2 (immediate s≥3). Choose n distinct A coordinate basis first vectors. In A row i occupied by one own mark, its own B⊗C matrix tangent y_i⊗C+B⊗z_i dimension 2b₀−1; foreign A arms give n−1 radial products projected into (B/⟨y_i⟩)⊗(C/⟨z_i⟩) dimension(b₀−1)^2. These projected products generically independent since pure products span quotient and each external mark can realize any nonzero projected pure pair by actual lifts, choose independent basis successively. For other A rows all n radial products independent generically (n≤b₀²). Each subset rank witness nonempty on common space of actual B/C factors with first vectors distinct basis; intersect. Direct sum gives full independent tangent rank n(a+2b₀−2). Hence actual receiver independence open on unrestricted first factors too. This does NOT assert projected arm specializations of §§2–3 themselves independent full tangents; opens intersect instead.

Augmented receiver full cross rank with one donor is another nonempty open: specialize aL₀ marks into L₀ width2 graph tiles with independent actual x basis and B/C slopes such that commutator with donor diagonal L,M invertible. Choose H cyclic shift eigenbasis of A on each receiver tile; both [L,H],[M,H] invertible as both diagonals distinct. Augmented receiver C/B arm images thus basis of A⊗B₀ / A⊗C₀ respectively. Choose arbitrary designation n actual, K fictitious (other variables unrestricted). Cross projected actual receiver arm rank4n and leakage injection from §§2–3 give actual full-column leakage modulo receiver span (disjoint image) on a literal parameter witness. These conditions are nonempty opens on common unrestricted actual receiver+filler factors with donor x basis, distinct slopes and free w. Our μ=λ² and monomial w witness is just specialization of this space, no binding constraints required. Different augmentation or independent receiver witnesses need not coincide literally. All intersection nonempty on irreducible product. Thus for ANY number of separate donors, each full-column cross rank open nonempty with common receiver+filler vars (possibly different witness), intersect all, receiver actual independence, donor diagonal and interdonor commutator cross opens. Free actual coefficient choice exists.

## 5. Unconditional all sufficiently large even-width floor
Take receiver minimal L₀ and n actual marks, add N=m−L₀ width2 donors, so total r=a m−K (K=s²), shape (a,2m,2m). At η→0 original true tangent columns fill all donor diagonals and interdonor cross, receiver diagonal independent rank n(a+4L₀−2), baseline receiver cross donor radial arms + actual receiver radial arms. The donor quotient after removing donor radial has dimension 2a b₀; actual receiver images 4n independent, leaving 4K. True η-normalized local relation vectors from each donor give a(a−2)=4K−1 additional independent cross columns in that quotient by §§2–4. Their limit spaces separated by donor pair, actual shared external tilts. Thus ambient codim at most receiver ν + N (one per donor), ν=a(2L₀)^2−n(a+4L₀−2). Algebra ν+N = m+K(a−2) = N_ambient−r(a+4m−2), using a(a−2)=4K−1. Opposite bound by parameter count; actual nonzero limit minor persists small η≠0. Hence generic independence at r=a m−s² for every m≥L₀. Once exact dimensional floor plateau reached, this is true floor. No independent seed missing. Coupled with (separately pending audit) unconditional ceiling in AOP-2-General-Odd-Square-Paired-Graph-Donor-Unconditional-Ceiling.md, this yields ALL expected ranks for odd a≥7, every sufficiently large even b=c: delete from independent floor, append to spanning ceiling. Still no odd long widths, no a3/5, no arbitrary central AOP claim. 
