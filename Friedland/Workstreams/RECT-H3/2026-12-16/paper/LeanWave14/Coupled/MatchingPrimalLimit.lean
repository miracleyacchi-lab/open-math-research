import MatchingWeightedLift

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial

noncomputable section
variable {a b c r t q : ℕ}

def matchWeight (m : Fin q) (δ : ℂ) (j : Fin q) : ℂ :=
  if j=m then δ else 1

def primalLimit (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (m : Fin q) : Submodule ℂ (Ambient a b c) :=
  limitRows fun δ =>
    thirdLimit (leftRaw p) (rightRaw p) (zbase Q)
      (weightedMotion E Q (matchWeight m δ))

theorem weightedLift_split (E : CoupledLayout c q) (g : Fin c) (z : Coords b)
    (u : Fin q × Fin a → ℂ) (m : Fin q) (δ : ℂ) :
    weightedLift E g z (matchWeight m δ) u =
      weightedLift E g z (matchWeight m 0) u +
        δ • box (fun i => u (m,i)) z (axis (E.edge m g)) := by
  funext p
  simp only [weightedLift,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  let f (j : Fin q) := box (fun i => u (j,i)) z (axis (E.edge j g)) p
  change (∑ j, matchWeight m δ j * f j) =
    (∑ j, matchWeight m 0 j * f j) + δ * f m
  have h (j : Fin q) : matchWeight m δ j * f j =
      matchWeight m 0 j * f j + (if j=m then δ * f m else 0) := by
    by_cases hj : j=m <;> simp [matchWeight,hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

theorem weightedLift_zero_congr (E : CoupledLayout c q) (g : Fin c) (z : Coords b)
    (u v : Fin q × Fin a → ℂ) (m : Fin q)
    (h : ∀ j i, j ≠ m → u (j,i) = v (j,i)) :
    weightedLift E g z (matchWeight m 0) u = weightedLift E g z (matchWeight m 0) v := by
  change (∑ j, matchWeight m 0 j • box (fun i => u (j,i)) z (axis (E.edge j g))) =
    (∑ j, matchWeight m 0 j • box (fun i => v (j,i)) z (axis (E.edge j g)))
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : j=m
  · simp [matchWeight,he]
  · rw [show (fun i => u (j,i)) = (fun i => v (j,i)) from funext fun i => h j i he]

theorem primal_unmatched (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (m : Fin q) (g : Fin c) (u : Fin t)
    (j : Fin q) (hj : j ≠ m) (y : Coords a)
    (h : ∃ v, ∀ k i, k ≠ m → donorEval E Q p g u v (k,i) = (if k=j then y i else 0)) :
    box y (rightRaw p (Q (g,u))) (axis (E.edge j g)) ∈ primalLimit E Q p m := by
  obtain ⟨v,hv⟩ := h
  let z := rightRaw p (Q (g,u))
  let W := donorEval E Q p g u v
  have he : weightedLift E g z (matchWeight m 0) W = box y z (axis (E.edge j g)) := by
    rw [weightedLift_zero_congr E g z W (fun p => if p.1=j then y p.2 else 0) m hv,
      weightedLift_private]
    simp [matchWeight,hj]
  refine leading_mem (w:=box (fun i => W (m,i)) z (axis (E.edge m g))) fun δ _ => ?_
  have H := weightedLift_donorEval E Q p (matchWeight m δ) g u v
  change weightedLift E g z (matchWeight m δ) W ∈ _ at H
  rwa [weightedLift_split,he] at H

theorem primal_matched_kernel (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (m : Fin q) (g : Fin c) (u : Fin t)
    (v : AssemblyDonorCol q t → ℂ)
    (h : ∀ k i, k ≠ m → donorEval E Q p g u v (k,i) = 0) :
    box (fun i => donorEval E Q p g u v (m,i)) (rightRaw p (Q (g,u)))
      (axis (E.edge m g)) ∈ primalLimit E Q p m := by
  let z := rightRaw p (Q (g,u))
  let W := donorEval E Q p g u v
  have he : weightedLift E g z (matchWeight m 0) W = 0 := by
    rw [weightedLift_zero_congr E g z W 0 m h, map_zero]
  refine constant_mem fun δ hδ => ?_
  have H := weightedLift_donorEval E Q p (matchWeight m δ) g u v
  change weightedLift E g z (matchWeight m δ) W ∈ _ at H
  rw [weightedLift_split,he,zero_add] at H
  simpa only [inv_smul_smul₀ hδ] using
    (thirdLimit (leftRaw p) (rightRaw p) (zbase Q)
      (weightedMotion E Q (matchWeight m δ))).smul_mem δ⁻¹ H

/-- The second nonzero specialization is performed only after global row
space surjectivity is proved in the common primal limit. -/
theorem grid_of_primal_limit (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (m : Fin q) (h : primalLimit E Q p m = ⊤) :
    GridSpan a b c r := by
  obtain ⟨δ,_,hδ⟩ := exists_top h
  obtain ⟨ε,_,hε⟩ := exists_top hδ
  exact grid_of_complex (complex_of_top _ _ _ hε)

#print axioms primal_unmatched
#print axioms primal_matched_kernel
#print axioms grid_of_primal_limit
end
end RectangularH3.Boundary.Matching
