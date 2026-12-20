import SharedSpineActualRadicalBorder
import SharedSpineActualSupportMinorPoly
import Mathlib.LinearAlgebra.Basis.Prod
namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix MvPolynomial

noncomputable def actual_radical_border_poly
    {Z I : Type*} {a b c : ℕ} (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ)
    (z : Fin c → MvPolynomial Z ℂ) (ρ : I → Vel a b) :
    Matrix (I ⊕ Fin c) (I ⊕ Fin c) (MvPolynomial Z ℂ) :=
  let M := actual_support_restrict_poly N x y ρ
  let H : Matrix I I (MvPolynomial Z ℂ) := fun i j =>
    ∑ p : Fin a, ∑ q : Fin b, ∑ k : Fin c, N (p,q,k) * z k *
      MvPolynomial.C (pairD (ρ i).1 (ρ j).1 (ρ i).2 (ρ j).2 p q)
  fromBlocks H M Mᵀ 0

theorem actual_radical_border_poly_rank
    {Z I : Type*} [Fintype I] {a b c : ℕ} (N : RawIndex a b c → MvPolynomial Z ℂ)
    (x : Fin a → MvPolynomial Z ℂ) (y : Fin b → MvPolynomial Z ℂ)
    (z : Fin c → MvPolynomial Z ℂ) (U : Submodule ℂ (Vel a b)) (bU : Basis I ℂ U)
    (v : Z → ℂ) :
    ((actual_radical_border_poly N x y z (fun l => (bU l).val)).map (eval v)).rank =
      finrank ℂ (LinearMap.range (literalRadicalBorder
        (fun i => eval v (x i)) (fun j => eval v (y j)) (fun k => eval v (z k))
        (fun p => eval v (N p)) U)) := by
  classical
  let xx := fun i => eval v (x i)
  let yy := fun j => eval v (y j)
  let zz := fun k => eval v (z k)
  let NN := fun p => eval v (N p)
  let L := literalRadicalBorder xx yy zz NN U
  let e := Pi.basisFun ℂ (Fin c)
  let ins := bU.prod e
  let outs := bU.dualBasis.prod e.dualBasis
  let A := U.subtype.dualMap.comp (rawThirdEval xx yy (rawNormal NN))
  let H := literalBorderHessian (rawNormal NN zz) U
  have hL (u : U) (w : Fin c → ℂ) : L (u,w) = (H u + A w,A.flip u) := rfl
  have hK (i : I) (k : Fin c) :
      A (e k) (bU i) = (actual_support_restrict_poly N x y (fun j => (bU j).val)).map
        (eval v) i k := by
    rw [actual_support_restrict_poly_eval]
    change rawNormal NN (e k) (pairD xx (bU i).val.1 yy (bU i).val.2) = _
    rw [show e k = Pi.single k 1 from Pi.basisFun_apply ℂ (Fin c) k]
    rw [rawNormal_apply,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold actual_static_support_restriction
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single k]
    · simp [NN, xx, yy]
    · intro k' _ hkk
      simp [Pi.single_eq_of_ne hkk]
    · simp
  have hE : (actual_radical_border_poly N x y z (fun l => (bU l).val)).map (eval v) =
      L.toMatrix ins outs := by
    ext (i | i) (j | j)
    · rw [LinearMap.toMatrix_apply,Module.Basis.prod_repr_inl,Module.Basis.dualBasis_repr]
      have hh : ins (.inl j) = (bU j,0) :=
        Prod.ext (bU.prod_apply_inl_fst e j) (bU.prod_apply_inl_snd e j)
      rw [hh,hL,map_zero,add_zero]
      change _ = rawNormal NN zz (pairD (bU i).val.1 (bU j).val.1 (bU i).val.2 (bU j).val.2)
      rw [rawNormal_apply,Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      change eval v (∑ p : Fin a, ∑ q : Fin b, ∑ k : Fin c, N (p,q,k) * z k *
          MvPolynomial.C (pairD (bU i).val.1 (bU j).val.1 (bU i).val.2 (bU j).val.2 p q)) = _
      simp [NN,zz]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro k _
      ring
    · rw [LinearMap.toMatrix_apply,Module.Basis.prod_repr_inl,Module.Basis.dualBasis_repr]
      have hh : ins (.inr j) = (0,e j) :=
        Prod.ext (bU.prod_apply_inr_fst e j) (bU.prod_apply_inr_snd e j)
      rw [hh,hL,map_zero,zero_add]
      exact (hK i j).symm
    · rw [LinearMap.toMatrix_apply,Module.Basis.prod_repr_inr,Module.Basis.dualBasis_repr]
      have hh : ins (.inl j) = (bU j,0) :=
        Prod.ext (bU.prod_apply_inl_fst e j) (bU.prod_apply_inl_snd e j)
      rw [hh,hL]
      exact (hK j i).symm
    · rw [LinearMap.toMatrix_apply,Module.Basis.prod_repr_inr,Module.Basis.dualBasis_repr]
      have hh : ins (.inr j) = (0,e j) :=
        Prod.ext (bU.prod_apply_inr_fst e j) (bU.prod_apply_inr_snd e j)
      rw [hh,hL,map_zero]
      change eval v 0 = (A.flip 0) (e i)
      simp
  rw [hE,Matrix.rank_eq_finrank_range_toLin _ outs ins,Matrix.toLin_toMatrix]

#print axioms actual_radical_border_poly_rank
end RectangularH3.SharedSpine.Literal
