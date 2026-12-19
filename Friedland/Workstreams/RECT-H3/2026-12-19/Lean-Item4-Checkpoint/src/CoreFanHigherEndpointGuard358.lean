import CoreFanHigherEndpointChart356
import Mathlib.Algebra.MvPolynomial.Basic

/-! The guard may be pulled back *after* fixing the genuinely feasible
donor basis. This is essential for chart coordinates which include that
basis change. Numerator nonvanishing is tested at the exact endpoint probe. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

theorem higher_endpoint_fixed358 [IsAlgClosed ℂ] {m d : ℕ} {D : Type}
    [AddCommGroup D] [Module ℂ D]
    (F : HigherV216 ℂ d →ₗ[ℂ] ((Fin m → HigherV216 ℂ d) × D))
    (E : Fin m → HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d)
    (hBase : HigherAllProducts213 (higherFirstBase216 F E))
    (guard : MvPolynomial (HigherEndpointIndex210 (Fin m) d) ℂ) (hg : guard≠0) :
    ∃ pt : HigherEndpointIndex210 (Fin m) d → ℂ,
      eval pt guard≠0 ∧
      let A := higherEndpointChanges216 (higherEndpointOrigin216 F E) pt
      let base := higherFirstBase216 F E
      let rows := higherOneMarkedRows214 base none (higherDonor216 m) A m
      HigherAllProducts213 rows ∧
      ∀ v, rows (Pi.single (higherLastRow214 (none : Option (Fin m)) m) v) =
        ((fun i => E i ((Matrix.of (fun a b => pt (i,a,b))).toLin' v)),(F v).2) := by
  classical
  let origin := higherEndpointOrigin216 F E
  obtain ⟨pt,hpt,hB⟩ := higherAffineChanges_common210 origin guard hg
  let A := higherEndpointChanges216 origin pt
  let base := higherFirstBase216 F E
  refine ⟨pt,hpt,?_,?_⟩
  · apply higherOneMarked_closed214 base none (higherDonor216 m) A m hBase
    intro j hj
    have hC : (A j).charpoly =
        (Matrix.of (fun a b => pt (⟨j,hj⟩,a,b)) - origin ⟨j,hj⟩).charpoly := by
      dsimp only [A,higherEndpointChanges216]
      rw [dif_pos hj, Matrix.charpoly_toLin']
    rw [hC]
    exact ⟨IsAlgClosed.splits _,hB ⟨j,hj⟩⟩
  · intro v
    rw [higherOneMarked_last214, higherFirstBase_extra216]
    exact higherEndpoints_sum217 F E pt v

theorem higher_guard_pullback358 {S J : Type}
    (g : MvPolynomial J ℂ) (read : (S → ℂ) → J → ℂ)
    (p q : J → MvPolynomial S ℂ) (den : MvPolynomial S ℂ) (probe : S → ℂ)
    (hd : eval probe den≠0) (hq : ∀ j, eval probe (q j)≠0)
    (he : ∀ v, eval v den≠0 → ∀ j, eval v (q j) * read v j = eval v (p j))
    (hg : eval (read probe) g≠0) :
    ∃ H : MvPolynomial S ℂ, eval probe H≠0 ∧
      ∀ v, eval v H≠0 → eval v den≠0 ∧ eval (read v) g≠0 := by
  have aux (r : MvPolynomial J ℂ) :
      ∃ P Q : MvPolynomial S ℂ, eval probe Q≠0 ∧
        ∀ v, eval v den≠0 → eval v P=eval v Q * eval (read v) r := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      exact ⟨C a,1,by simp,fun v _ => by simp⟩
    | add f₁ f₂ h₁ h₂ =>
      obtain ⟨P₁,Q₁,hQ₁,hP₁⟩ := h₁
      obtain ⟨P₂,Q₂,hQ₂,hP₂⟩ := h₂
      refine ⟨P₁*Q₂+Q₁*P₂,Q₁*Q₂,by simp [hQ₁,hQ₂],fun v hv => ?_⟩
      simp only [map_add,map_mul,hP₁ v hv,hP₂ v hv]
      ring
    | mul_X r j hr =>
      obtain ⟨P,Q,hQ,hP⟩ := hr
      refine ⟨P*p j,Q*q j,by simp [hQ,hq],fun v hv => ?_⟩
      simp only [map_mul,hP v hv,eval_X]
      rw [←he v hv j]
      ring
  obtain ⟨P,Q,hQ,hP⟩ := aux g
  refine ⟨den*P,?_,fun v hv => ?_⟩
  · rw [map_mul,hP probe hd]
    exact mul_ne_zero hd (mul_ne_zero hQ hg)
  · rw [map_mul,mul_ne_zero_iff] at hv
    refine ⟨hv.1,fun h => hv.2 ?_⟩
    rw [hP v hv.1,h,mul_zero]

#print axioms higher_endpoint_fixed358
#print axioms higher_guard_pullback358
end
end RectangularH3.FortyEight.SmallWide
