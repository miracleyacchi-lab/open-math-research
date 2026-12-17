import FortyEightPivotColumns136
import FortyEightCorrelatedEval134
import FortyEightRowMinor
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Logic.Equiv.Fintype

namespace RectangularH3.FortyEight
open Matrix Module Set
open scoped Matrix
noncomputable section
variable {K F A : Type*} [Field K] [Field F] [Algebra K F] [Fintype A]

private theorem dotBilin_inj136 :
    Function.Injective (dotProductBilin F F : (A → F) →ₗ[F] Dual F (A → F)) := by
  classical
  intro x y h
  ext i
  have he := congrArg (fun f : Dual F (A → F) => f (Pi.single i 1)) h
  simpa only [dotProductBilin_apply_apply, dotProduct_single_one] using he

private theorem pivotColumn_dot136 {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q]
    (M : Matrix P P F) (B : Matrix P Q F) (hd : M.det ≠ 0) (j : Q) (i : P) :
    pivotColumn136 M B j ⬝ᵥ Sum.elim (M i) (B i) = 0 := by
  have hm : pivotParam136 M B (Pi.single j 1) ∈ LinearMap.ker (ownerBlock136 M B) :=
    (pivotParam_ker136 M B hd) ▸ LinearMap.mem_range_self _ _
  rw [pivotParam_single136] at hm
  have h := congrFun (LinearMap.mem_ker.mp hm) i
  change (M i ⬝ᵥ (fun k => pivotColumn136 M B j (Sum.inl k))) +
    (B i ⬝ᵥ (fun k => pivotColumn136 M B j (Sum.inr k))) = 0 at h
  rw [dotProduct_comm]
  simpa only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h

theorem owner_pivot_basis136 {m : ℕ} (v : Fin m → A → K)
    (hv : LinearIndependent K v) :
    ∃ p : Fin (Fintype.card A - m) → A → K,
      LinearIndependent F (fun j => dotProductBilin F F (algebraMap K F ∘ p j)) ∧
      Submodule.span F (range fun j => dotProductBilin F F (algebraMap K F ∘ p j)) =
        (Submodule.span F (range fun i => algebraMap K F ∘ v i)).dualAnnihilator := by
  classical
  let V : Matrix A (Fin m) K := Matrix.of (fun a i => v i a)
  obtain ⟨s,hs⟩ := nonzero_row_minor V hv
  let Q := {a : A // a ∉ range s}
  let g : Fin m ≃ {a : A // a ∈ range s} := Equiv.ofInjective s s.injective
  let e : Fin m ⊕ Q ≃ A := (Equiv.sumCongr g (Equiv.refl Q)).trans (Equiv.sumCompl _)
  have he (i : Fin m) : e (Sum.inl i) = s i := rfl
  let M : Matrix (Fin m) (Fin m) K := Matrix.of (fun i j => v i (e (Sum.inl j)))
  let B : Matrix (Fin m) Q K := Matrix.of (fun i j => v i (e (Sum.inr j)))
  have hdet : M.det ≠ 0 := by
    have ht : M = (V.submatrix s id)ᵀ := by
      ext i j
      exact congrArg (v i) (he j)
    rw [ht, Matrix.det_transpose]
    exact hs
  let R : Matrix (Fin m) (Fin m) F := M.map (algebraMap K F)
  let D : Matrix (Fin m) Q F := B.map (algebraMap K F)
  have hR : R.det ≠ 0 := by
    rw [show R.det = algebraMap K F M.det from ((algebraMap K F).map_det M).symm]
    exact (map_ne_zero (algebraMap K F)).mpr hdet
  have hq : Fintype.card Q = Fintype.card A - m := by
    have hh := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin] at hh
    omega
  let u : Fin (Fintype.card A - m) ≃ Q := (Fintype.equivFinOfCardEq hq).symm
  let p (j : Fin (Fintype.card A - m)) (a : A) : K := pivotColumn136 M B (u j) (e.symm a)
  let f (j : Fin (Fintype.card A - m)) : A → F := algebraMap K F ∘ p j
  have hf (j a) : f j a = pivotColumn136 R D (u j) (e.symm a) :=
    congrFun (map_pivotColumn136 (algebraMap K F) M B (u j)) (e.symm a)
  let T : ((Fin m → F) × (Q → F)) ≃ₗ[F] (A → F) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) Q F F).symm.trans
      (LinearEquiv.funCongrLeft F F e.symm)
  have hT (j : Q) : T ((fun i => pivotColumn136 R D j (Sum.inl i)),
      (fun i => pivotColumn136 R D j (Sum.inr i))) = pivotColumn136 R D j ∘ e.symm := by
    funext a
    change Sum.elim _ _ (e.symm a) = _
    change _ = pivotColumn136 R D j (e.symm a)
    cases e.symm a <;> rfl
  have hli0 := ((pivotColumns_independent136 R D hR).map' T.toLinearMap
    (LinearMap.ker_eq_bot.mpr T.injective)).comp u u.injective
  have hli : LinearIndependent F f := by
    have heq : f = fun j => T ((fun i => pivotColumn136 R D (u j) (Sum.inl i)),
        (fun i => pivotColumn136 R D (u j) (Sum.inr i))) := by
      funext j a
      exact (hf j a).trans (congrFun (hT (u j)) a).symm
    rw [heq]
    exact hli0
  let W := Submodule.span F (range fun i => algebraMap K F ∘ v i)
  have hvF : LinearIndependent F (fun i => algebraMap K F ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  have hdim : finrank F W.dualAnnihilator = Fintype.card A - m := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [show finrank F W = Fintype.card (Fin m) from finrank_span_eq_card hvF,
      Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
    omega
  have hi : LinearIndependent F (fun j => dotProductBilin F F (f j)) :=
    hli.map' _ (LinearMap.ker_eq_bot.mpr (dotBilin_inj136 (F := F)))
  refine ⟨p,hi,?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    apply LinearMap.mem_ker.mp
    refine (Submodule.span_le.mpr ?_ : W ≤ LinearMap.ker (dotProductBilin F F (f j))) hw
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change f j ⬝ᵥ (algebraMap K F ∘ v i) = 0
    unfold dotProduct
    rw [← e.sum_comp]
    have he' (a : Fin m ⊕ Q) : algebraMap K F (v i (e a)) = Sum.elim (R i) (D i) a := by
      cases a <;> rfl
    simpa only [hf, Function.comp_apply, e.symm_apply_apply, he', dotProduct] using
      pivotColumn_dot136 R D hR (u j) i
  · rw [show finrank F (Submodule.span F (range fun j => dotProductBilin F F (f j))) =
        Fintype.card (Fin (Fintype.card A - m)) from finrank_span_eq_card hi,
      Fintype.card_fin, ← hdim]

#print axioms owner_pivot_basis136
end
end RectangularH3.FortyEight
