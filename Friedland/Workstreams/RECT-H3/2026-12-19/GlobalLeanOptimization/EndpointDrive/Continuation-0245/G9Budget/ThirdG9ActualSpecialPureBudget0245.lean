import ThirdG8ActualGuardedCost0245
import ThirdG8ActualSingleStarCost0245
import ThirdG9ActualSpecialMargin0245
import ThirdG8ActualRankOneBook0245
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {C : Type*} [Fintype C] {s : ℕ}

/-- For an actual one-star placement with no mixed bridge, the full
radial count s and actual delivered edge count suffice. The latter may
include one extra ordinary direction (the ceiling case). -/
theorem g8_actual_special_dp_budget0245 (part : ℕ → C) (sel : ℕ → Prop)
    (shape : C → G8SingleStarFibre0245) (r W D : ℕ)
    (hr : 2≤r) (hW : 0<W)
    (hShapes : ∀ b, g8ActualFibreSelections0134 (s:=s) part sel b = (shape b).flags)
    (hLegal : ∀ b, (shape b).legal W)
    (hEdges : D ≤ 2*(∑ b, (shape b).degree)) :
    let θ : ℚ := min 1 ((2*(r:ℚ)-1)/(2*W))
    (s:ℚ)+θ*D ≤ ∑ b, (g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r : ℚ) := by
  classical
  dsimp only
  let θ : ℚ := min 1 ((2*(r:ℚ)-1)/(2*W))
  have hf : (∑ b, (shape b).flags.length)=s := by
    simp_rw [← hShapes]
    exact g8_actual_fibre_lengths_sum0245 part sel
  have hfQ : (∑ b, ((shape b).flags.length:ℚ))=s := by exact_mod_cast hf
  have heQ : (D:ℚ)≤2*(∑ b, ((shape b).degree:ℚ)) := by exact_mod_cast hEdges
  have hLocal (b : C) :
      ((shape b).flags.length:ℚ)+θ*((2:ℚ)*(shape b).degree) ≤
        (g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r:ℚ) := by
    rw [hShapes]
    exact g8_single_star_fibre_margin0245 (shape b) r W hr hW (hLegal b)
  have hPaid := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => hLocal b)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hfQ] at hPaid
  have hrQ : (2:ℚ)≤r := by exact_mod_cast hr
  have hWQ : (0:ℚ)<W := by exact_mod_cast hW
  have hθ : 0≤θ := le_min zero_le_one (div_nonneg (by linarith) (by positivity))
  have hh := mul_le_mul_of_nonneg_left heQ hθ
  linarith only [hh,hPaid]

/-- Every positive rank of an actual unbridged special-source donor
roster pays the strict normalized projective budget. All numerical
conditions are supplied by the same exact one-star and radial rules;
there is no remaining rank-wise hLoss, hOrd or hBook in this branch.
The actual placement and recipient geometry are kept explicit. -/
theorem g9_actual_special_pure_strict_budget0245 (part : ℕ → C) (sel : ℕ → Prop)
    (shape : C → G8SingleStarFibre0245) (A B t q D r : ℕ)
    (ht : 6≤t) (hq : 1≤q) (htq : q+2≤t)
    (hA : t+q+1≤A) (hAB : A≤B)
    (hr : 0<r) (hrA : r≤A)
    (hArea : s+D=A*B)
    (hDemand : (D:ℤ)=(q:ℤ)*((A:ℤ)+B-q-1))
    (hShapes : ∀ b, g8ActualFibreSelections0134 (s:=s) part sel b = (shape b).flags)
    (hLegal : ∀ b, (shape b).legal (max 3 q+1))
    (hEdges : D≤2*(∑ b, (shape b).degree)) :
    r*(A+B-r)-1 < ∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r := by
  by_cases hR : r=1
  · subst r
    exact g8_actual_rank_one_projector_budget0245 A B t q s D s part sel ht (by omega) hA hAB
      hArea hDemand (Nat.sub_le _ _)
  let W := max 3 q+1
  let θ : ℚ := min 1 ((2*(r:ℚ)-1)/(2*W))
  have h2 : 2≤r := by omega
  have hRaw := g8_actual_special_dp_budget0245 part sel shape r W D h2
    (by dsimp [W]; omega) hShapes hLegal hEdges
  change (s:ℚ)+θ*D ≤ _ at hRaw
  have hM := g9_actual_special_loss0245 t q A B r ht hq htq hA hAB h2 hrA
  change (q:ℚ)*((A:ℚ)+B-q-1)*(1-θ) + (2-min ((r:ℚ)-1) 2) ≤
    ((A:ℚ)-r)*((B:ℚ)-r) at hM
  have hDemand' : (D:ℚ)=(q:ℚ)*((A:ℚ)+B-q-1) := by exact_mod_cast hDemand
  rw [← hDemand'] at hM
  have hAq : (s:ℚ)+D=(A:ℚ)*B := by exact_mod_cast hArea
  have hδ : 0≤(2:ℚ)-min ((r:ℚ)-1) 2 := sub_nonneg.mpr (min_le_right _ _)
  have hLower : (r:ℚ)*((A:ℚ)+B-r) ≤ (s:ℚ)+θ*D := by
    nlinarith only [hM,hAq,hδ]
  have hLe := hLower.trans hRaw
  have hSub : r≤A+B := by omega
  have hInt : r*(A+B-r) ≤
      ∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r := by
    have hh : ((r*(A+B-r):ℕ):ℚ) ≤
        ((∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r : ℕ):ℚ) := by
      rw [Nat.cast_mul,Nat.cast_sub hSub,Nat.cast_add,Nat.cast_sum]
      exact hLe
    exact_mod_cast hh
  have hPos : 0<r*(A+B-r) := Nat.mul_pos hr (by omega)
  omega

#print axioms g8_actual_special_dp_budget0245
#print axioms g9_actual_special_pure_strict_budget0245
end RectangularH3.ThirdG9
