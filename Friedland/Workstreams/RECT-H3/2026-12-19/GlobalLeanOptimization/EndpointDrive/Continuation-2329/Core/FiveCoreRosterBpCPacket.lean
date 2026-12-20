import FiveCoreOriginalRoster
import FiveCoreRosterPacketExtend
import FiveCoreDiffBpCPivotWitness

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

abbrev rosterN {A B C : ℕ} (g : OriginalRoster A B C) := (originalRosterType g).width
abbrev rosterR {A B C : ℕ} (g : OriginalRoster A B C) := (originalRosterType g).radials
abbrev rosterH {A B C : ℕ} (g : OriginalRoster A B C) := (originalRosterType g).quotient

def rosterSelected (i : Fin 6) : Prop := i.val < 5

theorem original_roster_BpC_pair {A B C : ℕ} (s : Fin B) (t : Fin C) :
    ∃ (x : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin 6 → ℂ)
      (y : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin (rosterN g) → ℂ),
      Function.Injective (physicalPairMatrix x y
        (fun g => physicalBlockChart (x g) (y g) (originalRosterType g).split)
          rosterSelected (.inr (.inl s)) (.inr (.inr t))).mulVec := by
  let ι : Bool → OriginalRoster A B C
    | false => .inr (.inl s)
    | true => .inr (.inr t)
  have hι : Function.Injective ι := by
    intro u v H
    cases u <;> cases v <;> first | rfl | simp [ι] at H
  let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ
    | false => fun v i => (DiffBpCPhysical.x false v i : ℂ)
    | true => fun v i => (DiffBpCPhysical.x true v i : ℂ)
  let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ
    | false => fun v j => (DiffBpCPhysical.y false v j : ℂ)
    | true => fun v j => (DiffBpCPhysical.y true v j : ℂ)
  have hQ :
      physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
        x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
        rosterSelected false true =
      physicalPairMatrix
        (fun g ν i => (DiffBpCPhysical.x g ν i : ℂ))
        (fun g ν j => (DiffBpCPhysical.y g ν j : ℂ))
        (fun g => physicalBlockChart (fun ν i => (DiffBpCPhysical.x g ν i : ℂ))
          (fun ν j => (DiffBpCPhysical.y g ν j : ℂ)) (DiffBpCPhysical.split g))
        DiffBpCPhysical.selected false true := by
    apply Matrix.ext
    intro row j
    rcases j with ⟨ν,k⟩
    cases row <;> rfl
  apply physical_pair_packet_extend ι hι false true rosterSelected
    (fun g => (originalRosterType g).split) x y
  exact hQ.symm ▸ DiffBpCPhysical.literal_diffBpC_in_pivot_chart

#print axioms original_roster_BpC_pair
end RectangularH3.FiveCorePoles.Cotangent
