import CoreFanHigherJointReserve369
import CoreFanHigherCandidateSeed374
import CoreFanHigherKeepChart372

/-! Full physical upper-core+reserve dominance from an arbitrary probe
in the marked record chart. No donor direct-sum or contact rank is
assumed of the probe. The augmented rank tests have their own canonical
seed and are enforced jointly before the genuine core is built. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

theorem higherJointFromProbe375 [IsAlgClosed ℂ] {m d D p E s T : ℕ} {Q : Type}
    [Fintype Q] [DecidableEq Q] (hm : 0<m) (hD : D≤d+1)
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (w : Fin (m+2) ≃ HigherMarked365 m)
    (hDim : Fintype.card Q=m*(d+1)+D) (hQ : Fintype.card Q=E) (hE : E≤p*(d+1))
    (R : HigherMarked365 m → Matrix Q Q ℂ) (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (M₁ : HigherMarked365 m → Matrix Q (Fin (d+1)) ℂ)
    (hp : ∀ j, (P j * M₁ j).det≠0)
    (hT : m+2≤T) (cap : T*(m+1)≤d+1)
    (extra : ReserveCell192 (higherMark369 hm e w) ↪ Fin s × Fin (T-(m+2)))
    (guard : MvPolynomial (ScalarGuardIndex199 (higherMark369 hm e w) s Q ⊕ HigherJointIndex365 m d Q) ℂ)
    (x₀ : ScalarGuardIndex199 (higherMark369 hm e w) s Q → ℂ)
    (hg : eval (Sum.elim x₀ (higherAllMarkedGraph365 R P M₁)) guard≠0) :
    ∃ x y, coreFanRealizes199 (higherMark369 hm e w) (higherReserveGraph369 (E:=E) e u R P) x y ∧
      eval (Sum.elim x y) guard≠0 := by
  obtain ⟨M₀,hM₀⟩ := higherCanonical_seed374 hD hDim
  let G := scalarSpecialize198 x₀ (rename Sum.swap guard)
  have hG (y : HigherJointIndex365 m d Q → ℂ) : eval y G=eval (Sum.elim x₀ y) guard := by
    unfold G
    have h : Sum.elim y x₀ ∘ Sum.swap = Sum.elim x₀ y := by
      funext j
      cases j <;> rfl
    rw [eval_scalarSpecialize198,eval_rename,h]
  obtain ⟨M,hM,hP',hGraph⟩ := higherCandidate_keepChart372 M₀ M₁ hM₀ R P G hp
    (by rw [hG]; exact hg)
  obtain ⟨ha,hb,hc,ht⟩ := (higherCandidateRanks_iff373 M).mp hM
  exact higherJointReserve369 hm e u w (higherRawDonor373 M)
    (M (.some none)).mulVecLin (M none).mulVecLin hDim hQ hE ha hb hc ht R P
    (fun j => by rw [higherOriginalRaw_eq373]; exact hP' j) hT cap extra guard x₀
    (by rw [←hG]; simp only [higherOriginalRaw_eq373]; exact hGraph)

#print axioms higherJointFromProbe375
end
end RectangularH3.FortyEight.SmallWide
