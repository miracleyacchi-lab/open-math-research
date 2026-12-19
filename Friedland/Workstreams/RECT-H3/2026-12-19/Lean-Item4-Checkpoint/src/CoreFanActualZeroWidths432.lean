import CoreFanActualContactZero370
import CoreFanActualContactRank370

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact

/-- The zero-contact endpoint on the actual marked quotient: the width
is the full quotient tangent dimension. For full conormal support and
c>L the restricted outer flag is nonzero even at this endpoint. -/
theorem actual_zero_contact_widths432 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 (x ∘ e)).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 (x ∘ e)).y i y₀ ≠ 0)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun j => eval x (f j)) = 0)
    (hc : L a b < c) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let T := rawPairTangent313 (x ∘ e) i
    let Z := S.dualAnnihilator
    let K := (R ⊔ T).dualAnnihilator
    let G := slices293 (fun j => eval x (f j))
    let P := range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin)
    let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
    let g := finrank ℂ ↥(Z ⊓ K)
    P ≤ Z ∧
    (S.map R.mkQ ⊓ T.map R.mkQ = ⊥ →
      w = finrank ℂ (T.map R.mkQ) ∧ (0 < w ↔ 0 < finrank ℂ (T.map R.mkQ))) ∧
    (G.rank = c → 0 < g) := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let T := rawPairTangent313 (x ∘ e) i
  let Z := S.dualAnnihilator
  let K := (R ⊔ T).dualAnnihilator
  let G := slices293 (fun j => eval x (f j))
  let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
  let g := finrank ℂ ↥(Z ⊓ K)
  have hI := fan_contact_intersection_of_width315 (S.map R.mkQ) (T.map R.mkQ)
  change w + finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) = finrank ℂ (T.map R.mkQ) at hI
  have hT : finrank ℂ (T.map R.mkQ) ≤ L a b :=
    fan_quotient_pair_tangent_le316 _ i x₀ y₀ hx hy
  have hW : w ≤ L a b := by
    have h' := Nat.le_add_right w (finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ))
    exact (hI ▸ h').trans hT
  have hR := fan_actual_flag_readout320 e f x i
  change g + w = finrank ℂ Z at hR
  have hG : G.rank ≤ finrank ℂ Z := fan_actual_support_rank_le_flag322 e f x hf
  refine ⟨(actual_flag_support_comparison370 e f x hf).1,?_,?_⟩
  · intro h
    rw [h,finrank_bot,add_zero] at hI
    change w = finrank ℂ (T.map R.mkQ) ∧ (0 < w ↔ 0 < finrank ℂ (T.map R.mkQ))
    exact ⟨hI, by rw [hI]⟩
  · intro hp
    change 0 < g
    rw [hp] at hG
    omega

#print axioms actual_zero_contact_widths432
end RectangularH3.FortyEight.SmallWide
