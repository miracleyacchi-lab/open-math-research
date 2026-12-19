import CoreFanJointDenom318
import SmallWideCoreActualArc156
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! For the horizontal record use the intrinsic complementary graph
coordinates. An extension of the coordinate linear map gives polynomial
numerators from the ambient rational readout without adding unused
targets to the full Jacobian. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
open scoped BigOperators
noncomputable section

theorem fan_linear_readout_denominator321 {σ τ κ : Type*} [Fintype τ]
    (E : (τ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (D : MvPolynomial σ ℂ) (N : τ → MvPolynomial σ ℂ) :
    ∃ P : κ → MvPolynomial σ ℂ, ∀ x j,
      eval x (P j) / eval x D = E (fun i => eval x (N i) / eval x D) j := by
  classical
  let P (j : κ) := ∑ i, C (E (Pi.single i 1) j) * N i
  refine ⟨P,fun x j => ?_⟩
  let y : τ → ℂ := fun i => eval x (N i) / eval x D
  have hy : y = ∑ i, y i • (Pi.single i 1 : τ → ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change eval x (P j) / eval x D = E y j
  conv_rhs => rw [hy]
  simp only [P,map_sum,map_mul,eval_C,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [y]
  ring

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

def fanPackGraph321 : CoreArray154 n q p ≃ₗ[ℂ] (Fin p × Col149 n × Out149 q → ℂ) where
  toFun A i := A i.1 i.2.1 i.2.2
  invFun f i j d := f (i,j,d)
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with ⟨i,j,d⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fan_intrinsic_graph_reader321 (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ) :
    let W := LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k))
    ∃ d : ℕ, ∃ E : W ≃ₗ[ℂ] (Fin d → ℂ),
      ∃ L : (Fin p × Col149 n × Out149 q → ℂ) →ₗ[ℂ] (Fin d → ℂ),
        ∀ z : W, L (fanPackGraph321 z.val) = E z := by
  classical
  let W := LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k))
  let E := (Module.finBasis ℂ W).equivFun
  obtain ⟨A,hA⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨finrank ℂ W,E,
    (E.toLinearMap.comp A).comp (fanPackGraph321 (n:=n) (q:=q) (p:=p)).symm.toLinearMap,?_⟩
  intro z
  have h := LinearMap.congr_fun hA z
  change A z.val = z at h
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,h]

#print axioms fan_linear_readout_denominator321
#print axioms fan_intrinsic_graph_reader321
end
end RectangularH3.FortyEight.SmallWide
