# Intermediate triple family: independent review and checked literature overlap

2026-12-08 JST. This review concerns the exact family proposed by `proof_inventory` and independently reconstructed in
`../core/INTERMEDIATE_TRIPLE_FAMILY_AUDIT.md`.
It compares specified primary-source statements. It is not a claim to have checked every proof in the literature or established global priority.

## 1. Exact statements and compatibility with the obstructions

Let A, B, C be complex vector spaces of dimensions `3,2s+1,c`, where `s>=1` and `c>=3s`. Take `t=3s` general full Segre tangent points and E general additional first-factor-only arms `A tensor eta_e tensor zeta_e`. The proposed formula is

\[
\dim K=\bigl[3(s+1)(c-2s)-3E\bigr]_+.
\tag{1}
\]

This is a theorem for this one infinite parameter family. For s>=2 it lies in the missing range `b<t<2b-1`, with `b=2s+1`. For s=1 it has `(b,t)=(3,3)`. It therefore does not include the defective partial configurations `(b,t)=(3,4)` proved in `INTERMEDIATE_REDUCTION_AND_OBSTRUCTIONS.md`. In Abo–Ottaviani–Peterson notation, the statement is
`T(2,2s,c-1;3s;E,0,0)`.

I independently checked the supplied proof. It splits B into s pairs and a singleton. Three own points on each pair give a three-dimensional graph of a diagonalizable operator. Foreign marked columns contribute lines; their required independence is certified separately for each ordered pair on one irreducible eigenbasis/eigenvalue parameter space. The finite intersection of those nonempty opens supplies one common own tuple.

The external probe list consists of disjoint three-dimensional tiles, except for a singleton tile of three planes in a three-dimensional covector space. Its first probe has rank three. Two probes are jointly injective because the scalar coefficient matrix has a one-dimensional kernel with every coordinate nonzero and the three plane normals form a basis. Thus every prefix of the actual probe list has rank three per probe until the conormal is exhausted. This establishes (1) for every E by a matching parameter-count lower bound and nonzero-minor openness. It uses neither arbitrary residual rows nor a finite-rank extrapolation.

## 2. Resulting all-odd perfect square family

For odd `s>=3`, define

\[
a=2s+1,\qquad m=s(2s-1)=\frac{(a-1)(a-2)}2,
\qquad r=sm.
\tag{2}
\]

Then

\[
a+2m-2=(2s+1)(2s-1),\qquad
\frac{am^2}{a+2m-2}=s^2(2s-1)=r.
\]

Split a long axis of dimension m into one triple and `(m-3)/2` pairs. Give the triple `3s` own points and each pair `2s` own points. The counts sum to r. The exact pair theorem and (1) each give zero local conormal. Their maximal minors coexist on the same actual allocated-factor space, since the outside long factors for each local witness are free. Hence the full tangent map is surjective at r.

This is the exact expected generic rank for (2). In fact the format is perfect in the stronger all-secant sense: its ambient dimension is exactly r times the one-point tangent dimension, so the r tangent spaces in this witness are independent as well as spanning. Every subcollection has the expected dimension, and larger collections span.

For illustration, the first three formats are `(7,15,15)`, `(11,45,45)`, and `(15,91,91)`, with ranks 45, 225, and 637. These examples illustrate the proved family; they are not a statement that the individual formats were previously unresolved.

The allocation obstruction proved elsewhere in this bundle concerns `m=a^2`, not (2), and is compatible with this construction. The first dimension in (2) is at least seven, so neither the `(3,odd,odd)` critical defect nor the separate `(3,4,4)` lower-secant defect supplies an exception here.

## 3. Primary statements checked for direct overlap

All dimensions in (2) are affine vector-space dimensions and are odd. The corresponding projective dimensions are all even. This conversion matters when checking parity hypotheses.

| Primary source and statement inspected | Relation to (2) |
|---|---|
| Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5, Section 5, equations (5.1)–(5.11) | The listed cubic and near-cubic families have different dimensions. Equation (5.9) requires two even affine dimensions, whereas (2) has none. The unbalanced/boundary formulas also have different hypotheses. None of these displayed families directly states (2). |
| Lickteig, *Typical Tensorial Rank*, Linear Algebra Appl. 69 (1985), Corollary 3.4, Proposition 4.2, Theorem 4.4 and Corollary 4.5 | Corollary 3.4 requires two even affine dimensions. Proposition 4.2 concerns the two near-cubic shapes, and Theorem 4.4/Corollary 4.5 concern cubes. Theorem 3.3 gives a general upper bound with an additive term and does not, as stated, give the equality in (2). |
| Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3, Sections 3, 5 and 6 | The induction applies to partial tangent statements, but its application still requires the local inputs. The stated powers-of-projective-space and perfect-product families in Section 5 do not directly specialize to (2). Section 6 asks general perfectness questions; those questions are not theorems. Its odd projective-dimension terminology must not be read as odd affine dimension. |

Primary copies read:

- Friedland: https://arxiv.org/pdf/0805.3777
- Lickteig, author-hosted primary paper: https://people.tamu.edu/~jml/lickteig.pdf
- Abo–Ottaviani–Peterson: https://arxiv.org/pdf/math/0607191

The AOP failure `T(2,2,3;4;0,1,0)` in the proof of Lemma 3.15 is equivalent, by swapping the equal first two factors, to the `(3,3,4;t=4,E=1)` partial obstruction in this bundle. That known failure is a reason to retain the exact parameter restriction in (1); it is not a counterexample to (1).

## 4. Status and permissible conclusion

The local theorem and the resulting infinite perfect family pass this mathematical review. They are uniform internal results, with explicit actual-factor proofs. The checked primary statements do not directly subsume the all-odd family (2). This review does not exclude derivation from a more elaborate use of an existing induction, overlap with other papers, earlier unpublished arguments, or previously certified individual formats. No global novelty claim is justified by this limited comparison.

Neither (1) nor (2) resolves every intermediate triple format or the original Friedland parent. They provide a genuine infinite family below the quadratic-tail threshold while leaving the structural obstructions and the remaining parent problem in place.
