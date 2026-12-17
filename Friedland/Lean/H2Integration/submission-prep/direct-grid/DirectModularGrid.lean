import Mathlib

namespace ResearchVerification.Friedland.Submission.DirectGrid

open scoped BigOperators

variable {K I J C R : Type*} [CommRing K]
variable [Fintype I] [Fintype J] [Fintype C]
variable [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq C]

/-- The original Jacobian matrix, with a column for each of the three arms
of every actual point. -/
def tangent (X : R → I → K) (Y : R → J → K) (Z : R → C → K) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) K :=
  fun q (t, d) =>
    match d with
    | .inl i => if i = q.1 then Y t q.2.1 * Z t q.2.2 else 0
    | .inr (.inl j) => if j = q.2.1 then X t q.1 * Z t q.2.2 else 0
    | .inr (.inr k) => if k = q.2.2 then X t q.1 * Y t q.2.1 else 0

theorem matrix_action (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (w : R × (I ⊕ (J ⊕ C)) → K) (i : I) (j : J) (k : C) :
    (tangent X Y Z).mulVec w (i,j,k) =
      ∑ t : R, (w (t,.inl i) * (Y t j * Z t k) +
        X t i * (w (t,.inr (.inl j)) * Z t k) +
        X t i * (Y t j * w (t,.inr (.inr k)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [tangent, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
/-- Characteristic-zero lift of a finite modular right inverse. Generalizes
the GF(3) certificate lemma in the merged six-slice ancestor. The user
supplies an actual integer matrix and an actual modular right inverse. -/
theorem modular_right_inverse_lift {Q D : Type*} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime]
    (A : Matrix Q D ℤ) (B : Matrix D Q ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C₀ := A * B
  have hp : ((C₀.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C₀.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C₀ = A * B from rfl,
      Matrix.map_mul, h, Matrix.det_one]
  have hn : C₀.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hp
    exact zero_ne_one hp
  have hu : IsUnit (C₀.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C₀.det : ℂ) ≠ 0
    exact_mod_cast hn
  have hs : Function.Surjective (C₀.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

end ResearchVerification.Friedland.Submission.DirectGrid

namespace ResearchVerification.Friedland.Submission.DirectGrid
open scoped Nat BigOperators

theorem direct_bounded {p a m r D : ℕ} [Fact p.Prime] (hp : p ≤ D)
    (X : Fin r → Fin a → ZMod p) (Y Z : Fin r → Fin m → ZMod p)
    (hs : Function.Surjective (tangent X Y Z).mulVec) :
    ∃ x : Fin r → Fin a → Fin D, ∃ y z : Fin r → Fin m → Fin D,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
    ∃ u : Fin r → Fin a → ℂ, ∃ v w : Fin r → Fin m → ℂ,
    ∀ i j k, T i j k = ∑ t,
      (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
      ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
      ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  classical
  let x : Fin r → Fin a → Fin D := fun t i => ⟨(X t i).val, (ZMod.val_lt _).trans_le hp⟩
  let y : Fin r → Fin m → Fin D := fun t i => ⟨(Y t i).val, (ZMod.val_lt _).trans_le hp⟩
  let z : Fin r → Fin m → Fin D := fun t i => ⟨(Z t i).val, (ZMod.val_lt _).trans_le hp⟩
  let A := tangent (fun t i => ((x t i).val : ℤ))
    (fun t i => ((y t i).val : ℤ)) (fun t i => ((z t i).val : ℤ))
  have hA : A.map (Int.castRingHom (ZMod p)) = tangent X Y Z := by
    ext q c
    obtain ⟨t,d⟩ := c
    rcases d with i|j|k <;>
      simp only [A,Matrix.map_apply,tangent] <;> split <;> simp_all [x,y,z,ZMod.natCast_zmod_val]
  choose v hv using fun q : Fin a × Fin m × Fin m => hs (fun i => if i=q then 1 else 0)
  let B : Matrix (Fin r × (Fin a ⊕ (Fin m ⊕ Fin m))) (Fin a × Fin m × Fin m) ℤ :=
    fun c q => (v q c).val
  have hB (c : Fin r × (Fin a ⊕ (Fin m ⊕ Fin m))) (q : Fin a × Fin m × Fin m) :
      (B.map (Int.castRingHom (ZMod p))) c q = v q c := by
    change (((v q c).val : ℤ) : ZMod p) = v q c
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hI : A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) = 1 := by
    rw [hA]
    ext i j
    simp only [Matrix.mul_apply,hB]
    have H := congrFun (hv j) i
    simpa [Matrix.mulVec,dotProduct,Matrix.one_apply] using H
  have hC : A.map (Int.castRingHom ℂ) =
      tangent (fun t i => ((x t i).val : ℂ))
        (fun t i => ((y t i).val : ℂ)) (fun t i => ((z t i).val : ℂ)) := by
    ext q c
    obtain ⟨t,d⟩ := c
    rcases d with i|j|k <;> simp only [A,Matrix.map_apply,tangent] <;> split <;> simp_all
  have h := modular_right_inverse_lift p A B hI
  rw [hC] at h
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨w,hw⟩ := h (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i),fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action _ _ _ w i j k)

end ResearchVerification.Friedland.Submission.DirectGrid

namespace ResearchVerification.Friedland.Submission.DirectGrid
theorem transpose_surjective {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime] (A : Matrix D Q ℤ)
    (hk : ∀ v : Q → ZMod p,
      (A.map (Int.castRingHom (ZMod p))).mulVec v=0 → v=0) :
    Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let M : Matrix Q D (ZMod p) := A.transpose.map (Int.castRingHom (ZMod p))
  have hind : LinearIndependent (ZMod p) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hh : (A.map (Int.castRingHom (ZMod p))).mulVec f=0 := by
      funext d
      simpa [M,Matrix.row,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.transpose_apply,mul_comm] using congrFun hf d
    exact congrFun (hk f hh) q
  have hdim : Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod p) (Q → ZMod p) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hs : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose v hv using fun q : Q => hs (fun i => if i=q then 1 else 0)
  let B : Matrix D Q ℤ := fun d q => (v q d).val
  have hB (d : D) (q : Q) : (B.map (Int.castRingHom (ZMod p))) d q=v q d := by
    change (((v q d).val : ℤ) : ZMod p)=v q d
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply modular_right_inverse_lift p A.transpose B
  ext i j
  simp only [Matrix.mul_apply,hB]
  have H := congrFun (hv j) i
  simpa [M,Matrix.mulVec,dotProduct,Matrix.one_apply] using H


theorem complex_kernel {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime] (A : Matrix D Q ℤ)
    (H : ∀ v : Q → ZMod p, (A.map (Int.castRingHom (ZMod p))).mulVec v = 0 → v = 0)
    (v : Q → ℂ) (hv : (A.map (Int.castRingHom ℂ)).mulVec v = 0) : v = 0 := by
  classical
  have hs := transpose_surjective p A H
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hleft : B.transpose*(A.map (Int.castRingHom ℂ))=1 := by
    have hh := congrArg Matrix.transpose hB
    have ht : (A.transpose.map (Int.castRingHom ℂ)).transpose=
        A.map (Int.castRingHom ℂ) := by
      ext i j
      rfl
    rw [Matrix.transpose_mul] at hh
    change B.transpose * (A.transpose.map (Int.castRingHom ℂ)).transpose = (1 : Matrix Q Q ℂ).transpose at hh
    rw [ht,Matrix.transpose_one] at hh
    exact hh
  have hh := congrArg B.transpose.mulVec hv
  rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh
end ResearchVerification.Friedland.Submission.DirectGrid
