# Improved two-pencil dimension lemma: linear G/n gate

Immutable strengthening of Section2 of AOP-LoneBinary-MaterialSkew-LargerTinyLow-CollectiveTwoPencil-Tags.md. The actual same-type, TAG, rank and support geometry unchanged. This removes e=o(d³) from the EXACT-DIVISIBILITY two-pencil scope (literal e|Tκ still required). Mathematical audit requested.

Let X complex n×G variables, τ_j distinct scalars, a_i distinct scalars not equal any τ_j. Let X'_{ij}=(τ_j−a_i)X_{ij}. For any r1,r2, the simultaneous rank≤r1,≤r2 locus has affine dimension at most G(r1+r2)/2 whenever G≥10n. (n=0 trivial.) Earlier proof used G>4n²; improved via subspace small-growth chain lemma and SUM exceptional-rank drop.

## 1. Small-growth subspace lemma

Fix diagonal D with distinct eigenvalues acting on W=C^n (shift by a scalar if necessary to make invertible; growth U+DU unchanged). For every integer s≥0, the family of subspaces U (of any fixed dimension) with
  dim(U+DU)−dim U ≤s
has algebraic dimension≤n s.

Proof. Write actual growth s0≤s. Define U_j=∩_{i=0}^j D^{-i}U, decreasing. Its eventual stable subspace U∞ is D-invariant (all future iterates remain in U), and invertibility makes D(U∞)=U∞. Distinct eigenvalues imply finite possible coordinate subspaces (polynomial spectral projectors). Quotient by U∞, same growth s0, and filtration now eventually zero (intersections descend correctly since U∞⊂U and invariant). Work with these quotient spaces. The map D induces INJECTIVE
  U_{j+1}/U_{j+2} → U_j/U_{j+1}:
D maps U_{j+1} into U_j; if Dx∈U_{j+1}, then x∈U_{j+2}. Write δ_j=dim U_j−dim U_{j+1}; thus δ_{j+1}≤δ_j, δ0=s0 (dimension U/(U∩D^{-1}U) equals growth). Descend through j from deepest nonzero: the image under D of a chosen basis of higher quotient is independent in this quotient; supplement with δ_j−δ_{j+1} NEW generator vectors in U_j. Each newly chosen vector at level j and its subsequent j D-iterates lie in successively lower U levels and their quotient classes form the respective injected chain. By downward induction the union of all such chains spans U along its filtration and is a basis in quotient. There are Σ(δ_j−δ_{j+1})=s0 seed vectors total. Restore invariant coordinate part; choose seeds in its fixed coordinate complement. For each possible finite chain-length list, U is the span of the invariant part and those iterates of s0 arbitrary ambient seed vectors. This parameter space has dimension≤n s0 and taking its rational Grassmann span image does not enlarge it. Chain length lists finite for given n, invariant coordinate choice finite, s0≤s. This proves bound. No assumption of generic U.

## 2. Two-pencil incidence improvement

As prior lemma, choose left kernel subspaces V=L1 of dimension δ1=n−r1, U=L2 of dimension δ2=n−r2. For each column j of X, linear constraints are from
  E(t)=V+(t I−D) U, D=diag(a_i).
Let generic rank R=dim E(t)≥max(δ1,δ2), g=R−(δ1+δ2)/2≥0. In quotient by V, the linear pencil tπ|_U−πD|_U has generic rank s1=R−δ1. Both coefficients have rank≤s1 (at t=0 and leading coefficient t→∞). Thus
  dim(U+DU) ≤δ1+2s1,
  dim(U+DU)−δ2 ≤2R−δ1−δ2=2g.
By Section1 admissible U parameters dim≤2g n.

For fixed U, rank bound also gives dim(U+V)≤R (leading coefficient). Let W0=U∩V, j=dim V−dim W0≤R−δ2≤2g, codim W0 in U = δ2−δ1+j≤R−δ1≤2g. Parameter count for W0 inside U ≤2g n; for projected V/U subspace of W/U dim j ≤2g n; for lifting projected V into quotient by W0 ≤j dim(U/W0)≤2g n. Finite possible j, hence conditional V dimension≤6g n. Total left-kernel parameter dim≤8g n.

For fixed V,U let an n×(δ1+δ2) generator matrix of E(t) be chosen; entries linear in t. There is a nonzero R×R minor polynomial P(t) degree≤R≤n. If actual rank drops from R by d0 at t0, that minor submatrix has rank at most R−d0 at t0; constant invertible row operations yield ≥d0 rows zero at t0, thus its determinant polynomial divisible by (t−t0)^d0. Consequently SUM over DISTINCT τ_j of all rank drops is ≤deg P≤n. This replaces earlier crude n² exceptional-loss count. For fixed kernels, X solution dimension =Σ_j(n−rank E(τ_j))≤G(n−R)+n. For g>0 one has g≥1/2, so adding parameter cost gives ≤G(n−R)+10g n≤G(n−(δ1+δ2)/2) if G≥10n.

If g=0, R=δ1=δ2, small-growth bound shows U invariant (coordinate), and dim U+V≤R implies V=U. Finite such choices. Since τ_j−a_i all nonzero (in fact coordinate invariance enough except vanishing), E(τ_j)=U exactly; dimension G(n−δ). Union over finitely many rank strata and parameter incidences completes proof.

## 3. New scope consequence

In exact-divisibility TAG source, T~δ d,M~δ' d, chosen H'~H~ρe, G=H'/T∼e/d, row count per type/slot block n≤K=O(1+e/d²). If e≫d, then G/K→∞ ALWAYS (bound ratio comparable min(e/d,d)), regardless e/d³. Thus the exact genuine two-pencil bound applies using G≥10K for all material-skew tiny-low e≫d,e=o(b) under that source's literal e|Tκ and T small positive d proportionality. All physical source/3D tag plane counts fixed O(d), B pool C=T ceilκ/M=O((T/M)b) independent e; all matrix row/tag forms and actual low/high label counts already valid. No extra class/palette cost from n. Other owner B cap O(ed/b)=o(d) as proved, no ed=o(b) requirement. Therefore remove e=o(d³) gate in EXACT-DIVISIBILITY version. The nondivisible weighted-class extension still has separate medium/singleton physical class-count requirement K0=o(d), so this improved pencil lemma alone does not remove its e=o(d³) gate. No assertion all arbitrary material skew.