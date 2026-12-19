import CoreFanWeightedOutsideArc384
import CoreFanWeightedFlagMatrix382
import CoreFanWeightedRegularArc383

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
open scoped Matrix Polynomial
noncomputable section
variable {a b c r : ℕ} {J : Type*}
local notation "A" => Arm293 a b c r

theorem fan_weighted_selected_pair_freeze385 (x : A ⊕ J → ℂ)
    (o i : Fin r) (hne : i≠o) (v : Fin b → ℂ) (s : ℂ) :
    let z := fun j => (fanWeightedOutsideArc384 x o v j).eval s
    (extendedPair308 (c:=c) Sum.inl i).map (eval z) =
      (extendedPair308 (c:=c) Sum.inl i).map (eval x) := by
  dsimp only
  rw [extendedPair_eval308,extendedPair_eval308]
  ext ⟨p,q⟩ j
  rcases j with j | j <;>
    simp only [Matrix.map_apply,pairPoly300,Matrix.of_apply] <;>
    split_ifs <;> simp [fanWeightedOutsideArc384,hne]

/-- A selected form section kills the fixed selected tangent vector as a
polynomial, not merely to first order. The regularity guard contains
the base and all identities use the literal selected mark. -/
theorem fan_weighted_selected_annihilation385
    (x : A ⊕ J → ℂ) (o i : Fin r) (hne : i≠o) (v : Fin b → ℂ)
    (D : MvPolynomial (A ⊕ J) ℂ) (hD : eval x D≠0)
    (g : Fin a × Fin b → Polynomial ℂ)
    (u : Fin a × Fin b → ℂ)
    (hu : u∈range ((extendedPair308 (c:=c) Sum.inl i).map (eval x)).mulVecLin)
    (hg : ∀ s : ℂ,
      let z := fun j => (fanWeightedOutsideArc384 x o v j).eval s
      eval z D≠0 →
      (((extendedPair308 (c:=c) Sum.inl i).map (eval z)).transpose) *ᵥ
        (fun j => (g j).eval s)=0) :
    g ⬝ᵥ (Polynomial.C ∘ u)=0 := by
  let q := fanWeightedOutsideArc384 x o v
  apply fan_weighted_regular_arc_zero383
    (fun z => eval z D≠0) D (fun _ h => h) q
  · rw [show (fun j => (q j).eval 0)=x from fan_weighted_outside_arc_base384 x o v]
    exact hD
  intro s hs
  obtain ⟨w,rfl⟩ := hu
  have h := hg s hs
  rw [fan_weighted_selected_pair_freeze385 x o i hne v s] at h
  have hh := Matrix.dotProduct_transpose_mulVec
    ((extendedPair308 (c:=c) Sum.inl i).map (eval x)) w (fun j => (g j).eval s)
  rw [h,dotProduct_zero] at hh
  simpa only [dotProduct,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Matrix.mulVecLin_apply,Function.comp_apply,Polynomial.eval_C] using hh.symm

#print axioms fan_weighted_selected_pair_freeze385
#print axioms fan_weighted_selected_annihilation385
end
end RectangularH3.FortyEight.SmallWide
