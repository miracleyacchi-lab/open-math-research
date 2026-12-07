# Targeted primary-source check for intermediate partial triple tangents

2026-12-08 JST. This is a scoped literature check for the `3 x b x c` partial tangent problem. It is not an exhaustive bibliography and does not prove that a broader theorem is absent from the literature.

## 1. Abo--Ottaviani--Peterson

H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3; Transactions of the AMS 361 (2009), 767--792.

Primary text: https://arxiv.org/pdf/math/0607191

Publisher text: https://www.ams.org/tran/2009-361-02/S0002-9947-08-04725-9/S0002-9947-08-04725-9.pdf

The full-tangent plus first-only-arm question is `T(2,b-1,c-1;t;E,0,0)` in Definition 3.2. Theorems 3.4 and 3.5 are induction rules requiring respectively subabundant or superabundant true child statements. They are not unconditional rank formulas for this family.

The proof of Lemma 3.15, printed pages12--13 of the arXiv version, explicitly derives failure of `T(2,2,3;4;0,1,0)`. Swapping its equal three-dimensional factors gives failure with first-only arms. This directly matches the structural `(3,3,4;t4,E1)` obstruction in the accompanying note.

Proposition 4.10 gives projective secant dimension43 at five points of `P2 x P3 x P3`, hence affine tangent conormal dimension4 in `3 x 4 x 4`. A single first-only arm can remove at most three dimensions, so the corresponding partial problem remains defective when its naive count is zero.

## 2. Ottaviani's exterior-flattening presentation of Strassen

G. Ottaviani, *Symplectic bundles on the plane, secant varieties and Luroth quartics revisited*, arXiv:math/0702151v1.

Primary text: https://arxiv.org/pdf/math/0702151

Theorem 3.2 constructs the exterior flattening and proves the critical odd-square defect. Remark 3.3 records Strassen's hypersurface statement. In affine dimensions `3 x n x n`, odd n>=3, the critical `t=(3n-1)/2` full-tangent conormal has dimension one. One general first-only arm kills a nonzero conormal line, so this specific partial family is resolved immediately for E>=1. Remark 3.4 separately records the `3 x 4 x 4` five-point defect. The paper does not supply an all-parameter formula for the intermediate partial-tangent question posed here.

## 3. Gesmundo: a central-core input with a different scope

F. Gesmundo, *An asymptotic bound for secant varieties of Segre varieties*, arXiv:1209.1732v1.

Primary text: https://arxiv.org/pdf/1209.1732

Theorem 1.1 and its Section5 proof provide an explicit three-factor sufficient range `r<=abc/[64(a+b+c-2)]` for ordinary subcritical secants. The factor is `Theta3=Delta3/8`, with `Delta3=1/8`. The same proof gives the sharper dyadic version `r<=ABC/[8(A+B+C-2)]`, where A,B,C are powers of two no larger than a,b,c and each at least two, followed by subabundant dimension monotonicity. These hypotheses can be useful for a large restricted central core, but they do not prove maximal rank after arbitrary first-only arms near the partial critical count.

## Applicability conclusion

The checked primary statements do not justify replacing the coupled L_i spaces of the intermediate reduction by general independent Grassmann subspaces. Nor do they justify an exception-free expected partial-corank formula. The accompanying characteristic-zero skew argument supplies explicit failures, and the allocation theorem supplies an independent infinite obstruction to the pure-pair/triple square construction.

No general theorem resolving all remaining `(b,c,t,E)` was established from the sources inspected in this turn. This is a statement about the result of this targeted check, not a claim that every relevant paper has been examined.
