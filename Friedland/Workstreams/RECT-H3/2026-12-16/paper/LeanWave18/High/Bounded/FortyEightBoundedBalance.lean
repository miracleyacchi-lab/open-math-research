import FortyEightMinorChart
import FortyEightMinorScale

/-! A bounded representative for the balanced coefficients. The common
right transformation acts on every incidence row at once. -/
namespace RectangularH3.FortyEight
open Matrix Module
noncomputable section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {b N ρ : ℕ}

def rightLin (R : Matrix (Fin ρ) (Fin ρ) ℂ) :
    (Fin ρ → W) →ₗ[ℂ] (Fin ρ → W) where
  toFun v k := ∑ j, R j k • v j
  map_add' u v := by funext k; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext k
    change ∑ j, R j k • (c • v j) = c • ∑ j, R j k • v j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem right_incidence_le (S : Submodule ℂ (Fin b → V)) (x : Fin N → V)
    (A : Matrix (Fin N) (Fin ρ) ℂ) (R : Matrix (Fin ρ) (Fin ρ) ℂ) :
    finrank ℂ (incidence S x (A * R)) ≤ finrank ℂ (incidence S x A) := by
  have : FiniteDimensional ℂ (incidence S x A) := incidence_finite S x A
  apply le_trans _ (Submodule.finrank_map_le (rightLin R) (incidence S x A))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  refine Submodule.mem_map.mpr ⟨_,Submodule.subset_span ⟨t,rfl⟩,?_⟩
  funext k
  change (∑ j, R j k • (A t.2 j • S.mkQ (Pi.single t.1 (x t.2)))) =
    (A * R) t.2 k • S.mkQ (Pi.single t.1 (x t.2))
  rw [Matrix.mul_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_smul, mul_comm]

theorem maximal_bounded (A : Matrix (Fin N) (Fin ρ) ℂ) (h : MaximalBases A) :
    ∃ R : Matrix (Fin ρ) (Fin ρ) ℂ, MaximalBases (A * R) ∧
      ∀ i j, Complex.normSq ((A * R) i j) ≤ 1 := by
  obtain ⟨t,ht,_⟩ := h.2 ∅
  unfold minorDet at ht
  have hn : (A.submatrix t id).det ≠ 0 := Complex.normSq_pos.mp (ht.symm ▸ zero_lt_one)
  obtain ⟨R,_,hb,hu⟩ := bounded_chart A t hn (fun u => (h.1 u).trans_eq ht.symm)
  have he (u : Fin ρ ↪ Fin N) :
      Complex.normSq (minorDet (A * R) u) = Complex.normSq (minorDet A u) := by
    unfold minorDet
    rw [hu,ht,div_one]
  refine ⟨R,⟨fun u => (he u).trans_le (h.1 u),?_⟩,hb⟩
  intro S
  obtain ⟨u,hm,hs⟩ := h.2 S
  exact ⟨u,(he u).trans hm,hs⟩

theorem bounded_balance_incidence (S : Submodule ℂ (Fin b → V)) (x : Fin N → V)
    (A : Matrix (Fin N) (Fin ρ) ℂ)
    (hr : 0 < ρ) (hn : ρ ≤ N) (h : ∀ t, minorDet A t ≠ 0) :
    ∃ B : Matrix (Fin N) (Fin ρ) ℂ, MaximalBases B ∧
      (∀ i j, Complex.normSq (B i j) ≤ 1) ∧
      finrank ℂ (incidence S x B) ≤ finrank ℂ (incidence S x A) := by
  obtain ⟨r,_,hmax,hinc⟩ := balance_incidence S x A hr hn h
  obtain ⟨R,hm,hb⟩ := maximal_bounded _ hmax
  exact ⟨_, hm,hb,(right_incidence_le S x _ R).trans hinc⟩

#print axioms right_incidence_le
#print axioms maximal_bounded
#print axioms bounded_balance_incidence
end
end RectangularH3.FortyEight
