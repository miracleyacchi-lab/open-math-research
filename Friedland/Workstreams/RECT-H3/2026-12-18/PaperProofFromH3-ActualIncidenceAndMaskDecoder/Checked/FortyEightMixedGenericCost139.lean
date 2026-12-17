import FortyEightActualMixedJet139
import ActualOutsideMixedSpark139
import FortyEightActualFullIncidence139

/-! Simultaneous full spark and moving-contact cost for a supplied
polynomial family of independently indexed actual mixed lifts. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Set
noncomputable section
variable {r a b c k u N ρ H : ℕ}

theorem mixed_generic_cost139
    (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hLab : ∀ l, lab l ∈ Set.range s)
    (hCov : ∀ z (G : Equiv.Perm (Fin r)), (∀ l, G (s l) = s l) → ∀ l,
      actualLift139 lab U V (z ∘ markAction a b c G) l = actualLift139 lab U V z l)
    (hSize : H+ρ ≤ u) (hρ : 0<ρ) (hN : ρ≤N) (budget : ℝ)
    (hInput : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)) ∧
      LinearIndependent ℂ (fun l => (OutsideSelectedRadials133 z s).mkQ (actualLift139 lab U V z l)) ∧
      ∃ T : TensorIndex a b c → ℂ,
        (∀ l, actualLift139 lab U V z l ∈ actualContactPreimage133 z T) ∧
        finrank ℂ (jointProjectedContact133 z T) = H ∧
        ((∑ l, finrank ℂ (mixedTangentImage139 z T lab l) : ℕ) : ℝ) ≤ budget)) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      FullIncidence (r+H) ρ budget
        (fun t j i => yAt z t j * xAt z t i)
        (fun t i => xAt z (out t) i)) := by
  let W := polyMixedLift139 lab U V
  have hVal (z : Marks r a b c → ℂ) (l : Fin u) :
      mixedLiftValue139 W z l = actualLift139 lab U V z l := by
    funext j i
    simp only [W, mixedLiftValue139, polyMixedLift139, actualLift139, lift, xAt, yAt,
      map_add, map_mul, eval_X]
  have hCov' (z : Marks r a b c → ℂ) (G : Equiv.Perm (Fin r)) (hG : ∀ l, G (s l) = s l)
      (l : Fin u) : mixedLiftValue139 W (z ∘ markAction a b c G) l = mixedLiftValue139 W z l := by
    rw [hVal, hVal]
    exact hCov z G hG l
  have hSpark := actual_outside_mixed_spark_open139 (ρ := ρ) W s out hcover hCov'
  have hMax := max_rank28 (actualMixedRelation139 lab U V s out)
  refine ((hInput.and hSpark).and hMax).mono ?_
  rintro z ⟨⟨⟨hrad,hlip,T,hW,hH,hBudget⟩,hs⟩,hm⟩
  have hSize' : finrank ℂ (jointProjectedContact133 z T)+ρ ≤ u := hH.symm ▸ hSize
  have hR := outside_mixed_relation_rank139 (actualLift139 lab U V z) z T s out
    hcover hW hrad hlip hSize'
  have hfun : mixedLiftValue139 W z = actualLift139 lab U V z := funext (hVal z)
  obtain ⟨C,hC,A,hEq⟩ := hs (by rwa [hfun])
  simp only [hVal] at hEq
  have hc := actual_mixed_moving_cost139 lab U V z T s out hcover hW hLab hm C A hEq
  exact actual_to_full_incidence139 z T out C hρ hN hrad hC hH budget
    ((Nat.cast_le.mpr hc).trans hBudget)

#print axioms mixed_generic_cost139
end
end RectangularH3.FortyEight.Mixed
