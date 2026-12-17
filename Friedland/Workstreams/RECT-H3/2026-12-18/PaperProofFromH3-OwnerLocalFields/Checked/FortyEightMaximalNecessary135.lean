import FortyEightSupportNecessary135
import FortyEightMinorSupport

/-! The limiting MaximalBases code supplies the precise support property
without constructing a unit-tight representative at the limit. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section

theorem maximal_code_mixed_necessary135 {b n N rho : ℕ}
    (hb : 0<b) (hn : n≤b) (hrho : 0<rho)
    (A : Matrix (Fin N) (Fin rho) ℂ) (hA : MaximalBases A)
    (D : Fin b → Submodule ℂ (Fin N → ℂ)) {T Cost P : ℝ}
    (hcost : colRank D (LinearMap.range A.mulVecLin) ≤ P)
    (sampleLower : ∀ {W : Submodule ℂ (Fin N → ℂ)}, W ≤ LinearMap.range A.mulVecLin →
      ∀ (w : Fin N → ℂ) (S : Finset (Fin N)), w ∈ W →
        (∀ i, i ∈ S ↔ w i ≠ 0) →
        (N : ℝ)*(dimR W/rho) ≤ S.card →
        T*(dimR W/rho)-Cost ≤ ownerSampleMean133 (fun e : OrderedOwners133 n b =>
          tupleRank D W e)) :
    MixedNecessary134 n (rho : ℝ) (distinctProbability133 ℝ n b) T Cost
      (P/((b:ℝ)*rho)) :=
  supported_code_mixed_necessary135 hb hn hrho _ (maximal_rank hA)
    (fun W hW S hS => maximal_support hA W hW S hS) D hcost sampleLower

#print axioms maximal_code_mixed_necessary135
end
end RectangularH3.FortyEight
