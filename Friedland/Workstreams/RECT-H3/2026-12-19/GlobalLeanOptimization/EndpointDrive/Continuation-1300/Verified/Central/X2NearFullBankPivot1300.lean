import X2NearCompensationChart1237
import X2NearPivot0922

namespace RectangularH3.X2
open Matrix MvPolynomial Module

variable {b r m n : ℕ} {K : Type*} [Field K]

/-- A spanning actual pair bank admits a nonvanishing pivot on the
original marks. No independence or injectivity of each bank alone is assumed. -/
theorem near_full_bank_pivot1300
    (y : Fin r → Fin b → K) (p : Fin m → Fin r) (pn : Fin n → Fin r)
    (hFull : Submodule.span K (Set.range (y ∘ p)) ⊔ Submodule.span K (Set.range (y ∘ pn)) = ⊤) :
    ∃ pick : Fin b ↪ (Fin m ⊕ Fin n),
      ((nearCompensationActual1237 y p pn).submatrix id pick).det ≠ 0 := by
  classical
  let A := nearCompensationActual1237 y p pn
  have hcols : Set.range A.col = Set.range (y ∘ p) ∪ Set.range (y ∘ pn) := by
    ext f
    constructor
    · rintro ⟨j,rfl⟩
      cases j with
      | inl j => exact Or.inl ⟨j,rfl⟩
      | inr j => exact Or.inr ⟨j,rfl⟩
    · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact ⟨Sum.inl j,rfl⟩
      · exact ⟨Sum.inr j,rfl⟩
  have hs : LinearMap.range A.mulVecLin = ⊤ := by
    rw [Matrix.range_mulVecLin, hcols, Submodule.span_union, hFull]
  have hrA : A.rank = b := by
    rw [Matrix.rank, hs, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrAT : finrank K (LinearMap.range A.transpose.mulVecLin) = b := by
    change A.transpose.rank = b
    rwa [Matrix.rank_transpose]
  have hk := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [hrAT, finrank_fintype_fun_eq_card, Fintype.card_fin] at hk
  have hk0 : finrank K (LinearMap.ker A.transpose.mulVecLin) = 0 := by omega
  have hi : Function.Injective A.transpose.mulVec :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
  let M : Matrix (Fin b) (Fin m ⊕ Fin n) (MvPolynomial (Fin 3) K) := A.map C
  have hM : M.map (eval 0) = A := by
    ext i j
    exact eval_C _
  obtain ⟨pick,hp⟩ := near_minor_pivot_of_kernel0922 M (by rwa [hM])
  refine ⟨pick,?_⟩
  have he := (eval (0 : Fin 3 → K)).map_det (M.submatrix id pick)
  rw [he] at hp
  have hsub : (M.submatrix id pick).map (eval 0) = A.submatrix id pick := by
    ext i j
    exact congrFun (congrFun hM i) (pick j)
  simpa only [RingHom.mapMatrix_apply,hsub] using hp

#print axioms near_full_bank_pivot1300
end RectangularH3.X2
