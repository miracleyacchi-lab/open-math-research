import CenteredAllWidthsA39

namespace RectangularH3.Centered.ResidueGridAudit

/-- Read an accepted target at the actual cyclic donor phase, with no
independent residue divisibility or range hypothesis at the call site. -/
theorem WidthMass.atDonorPhase {a b : Nat} (mass : WidthMass a b)
    (c : Nat) (shape : pairedShape a b c = true) (i : Fin a) :
    let e := envelopeFor a b c
    let s := ((i.val + 3 : Int) * e.r) % e.a
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s) = some rc ∧
      keyOf rc = e.phaseKey s ∧ rc.packet.mass (e.phase s) := by
  let e := envelopeFor a b c
  let s := ((i.val + 3 : Int) * e.r) % e.a
  have ha : 0 < e.a := by
    change 0 < (a : Int)
    exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have ga : e.g ∣ e.a := by
    change ((Nat.gcd a _) : Int) ∣ (a : Int)
    exact_mod_cast Nat.gcd_dvd_left a _
  have gr : e.g ∣ e.r := by
    change ((Nat.gcd a _) : Int) ∣ (_ : Nat)
    exact_mod_cast Nat.gcd_dvd_right a _
  have ds : e.g ∣ s := by
    dsimp only [s]
    rw [Int.emod_def]
    exact dvd_sub (dvd_mul_of_dvd_right gr _) (dvd_mul_of_dvd_left ga _)
  exact mass c shape s
    ⟨Int.emod_nonneg _ (ne_of_gt ha), Int.emod_lt_of_pos _ ha⟩
    ds

theorem closedWidthMass39_atDonorPhase (b c : Nat) (hb : 39 ≤ b) (hb' : b < 4 * 39)
    (shape : pairedShape 39 b c = true) (i : Fin 39) :
    let e := envelopeFor 39 b c
    let s := ((i.val + 3 : Int) * e.r) % e.a
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s) = some rc ∧
      keyOf rc = e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  (closedWidthMass39 b hb hb').atDonorPhase c shape i

#print axioms WidthMass.atDonorPhase
#print axioms closedWidthMass39_atDonorPhase
end RectangularH3.Centered.ResidueGridAudit
