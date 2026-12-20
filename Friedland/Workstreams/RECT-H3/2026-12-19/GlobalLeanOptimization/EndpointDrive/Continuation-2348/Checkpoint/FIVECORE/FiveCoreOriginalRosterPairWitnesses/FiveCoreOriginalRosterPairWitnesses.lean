import FiveCoreRosterBpCPacket
import FiveCoreDiffAAPivotWitness
import FiveCoreDiffABpPivotWitness
import FiveCoreDiffBpAPivotWitness
import FiveCoreDiffBpBpPivotWitness
import FiveCoreDiffBpCPivotWitness
import FiveCoreDiffCBpPivotWitness
import FiveCoreDiffCCPivotWitness
import FiveCoreSameAPivotWitness
import FiveCoreSameBpPivotWitness
import FiveCoreSameCPivotWitness

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

set_option maxHeartbeats 600000 in
theorem original_roster_pair_witnesses {A B C : ℕ} (allowed : A=0 ∨ C=0)
    (s t : OriginalRoster A B C) :
    ∃ (x : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin 6 → ℂ)
      (y : ∀ g : OriginalRoster A B C, Fin (rosterR g) → Fin (rosterN g) → ℂ),
      Function.Injective (physicalPairMatrix x y
        (fun g => physicalBlockChart (x g) (y g) (originalRosterType g).split)
          rosterSelected s t).mulVec := by
  rcases s with s | s | s <;> rcases t with t | t | t
  · by_cases hne : s=t
    · subst t
      let ι (_ : Unit) : OriginalRoster A B C := .inl s
      have hι : Function.Injective ι := fun _ _ _ => Subsingleton.elim _ _
      let x (u : Unit) : Fin (rosterR (ι u)) → Fin 6 → ℂ := fun v z => (SameAPhysical.x false v z : ℂ)
      let y (u : Unit) : Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := fun v z => (SameAPhysical.y false v z : ℂ)
      apply physical_pair_packet_extend ι hι () () rosterSelected
        (fun g => (originalRosterType g).split) x y
      let j (_ : Unit) : Bool := false
      have hj : Function.Injective j := fun _ _ _ => Subsingleton.elim _ _
      have H := physicalPair_restrict_labels j hj () () SameAPhysical.selected
        (fun g v z => (SameAPhysical.x g v z : ℂ))
        (fun g v z => (SameAPhysical.y g v z : ℂ))
        (fun g => physicalBlockChart (fun v z => (SameAPhysical.x g v z : ℂ))
          (fun v z => (SameAPhysical.y g v z : ℂ)) (SameAPhysical.split g))
      have hQ :
          physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
            x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
            rosterSelected () () =
          physicalPairMatrix (n := SameAPhysical.n ∘ j) (r := SameAPhysical.r ∘ j)
            (h := SameAPhysical.h ∘ j)
            (fun g ν i => (SameAPhysical.x (j g) ν i : ℂ))
            (fun g ν z => (SameAPhysical.y (j g) ν z : ℂ))
            (fun g => physicalBlockChart (fun ν i => (SameAPhysical.x (j g) ν i : ℂ))
              (fun ν z => (SameAPhysical.y (j g) ν z : ℂ)) (SameAPhysical.split (j g)))
            SameAPhysical.selected () () := by
        apply Matrix.ext
        intro row p
        rcases p with ⟨ν,k⟩
        cases row <;> rfl
      exact hQ.symm ▸ (H ▸ SameAPhysical.literal_sameA_in_pivot_chart)
    · let ι : Bool → OriginalRoster A B C := (fun b => if b then .inl t else .inl s)
      have hι : Function.Injective ι := by
        intro u v H
        cases u <;> cases v <;> first | rfl | (simp [ι] at H; first | exact (hne H).elim | exact (hne H.symm).elim)
      let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ := by
        intro u
        cases u
        · exact fun v i => (DiffAAPhysical.x 0 v i : ℂ)
        · exact fun v i => (DiffAAPhysical.x 1 v i : ℂ)
      let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := by
        intro u
        cases u
        · exact fun v j => (DiffAAPhysical.y 0 v j : ℂ)
        · exact fun v j => (DiffAAPhysical.y 1 v j : ℂ)
      let labelMap (u : Bool) : Fin 2 := if u then 1 else 0
      have hj : Function.Injective labelMap := by
        intro u v H
        cases u <;> cases v <;> first | rfl | simp [labelMap] at H
      have H := physicalPair_restrict_labels labelMap hj false true DiffAAPhysical.selected
        (fun g ν i => (DiffAAPhysical.x g ν i : ℂ))
        (fun g ν z => (DiffAAPhysical.y g ν z : ℂ))
        (fun g => physicalBlockChart (fun ν i => (DiffAAPhysical.x g ν i : ℂ))
          (fun ν z => (DiffAAPhysical.y g ν z : ℂ)) (DiffAAPhysical.split g))
      have hQ :
          physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
            x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
            rosterSelected false true =
          physicalPairMatrix
            (fun g ν i => (DiffAAPhysical.x (labelMap g) ν i : ℂ))
            (fun g ν j => (DiffAAPhysical.y (labelMap g) ν j : ℂ))
            (fun g => physicalBlockChart (fun ν i => (DiffAAPhysical.x (labelMap g) ν i : ℂ))
              (fun ν j => (DiffAAPhysical.y (labelMap g) ν j : ℂ)) (DiffAAPhysical.split (labelMap g)))
            DiffAAPhysical.selected false true := by
        apply Matrix.ext
        intro row j
        rcases j with ⟨ν,k⟩
        cases row <;> rfl
      apply physical_pair_packet_extend ι hι false true rosterSelected
        (fun g => (originalRosterType g).split) x y
      exact hQ.symm ▸ (H ▸ DiffAAPhysical.literal_diffAA_in_pivot_chart)
  · let ι : Bool → OriginalRoster A B C := (fun b => if b then .inr (.inl t) else .inl s)
    have hι : Function.Injective ι := by
      intro u v H
      cases u <;> cases v <;> first | rfl | (simp [ι] at H)
    let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ := by
      intro u
      cases u
      · exact fun v i => (DiffABpPhysical.x false v i : ℂ)
      · exact fun v i => (DiffABpPhysical.x true v i : ℂ)
    let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := by
      intro u
      cases u
      · exact fun v j => (DiffABpPhysical.y false v j : ℂ)
      · exact fun v j => (DiffABpPhysical.y true v j : ℂ)
    have hQ :
        physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
          x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
          rosterSelected false true =
        physicalPairMatrix
          (fun g ν i => (DiffABpPhysical.x g ν i : ℂ))
          (fun g ν j => (DiffABpPhysical.y g ν j : ℂ))
          (fun g => physicalBlockChart (fun ν i => (DiffABpPhysical.x g ν i : ℂ))
            (fun ν j => (DiffABpPhysical.y g ν j : ℂ)) (DiffABpPhysical.split g))
          DiffABpPhysical.selected false true := by
      apply Matrix.ext
      intro row j
      rcases j with ⟨ν,k⟩
      cases row <;> rfl
    apply physical_pair_packet_extend ι hι false true rosterSelected
      (fun g => (originalRosterType g).split) x y
    exact hQ.symm ▸ DiffABpPhysical.literal_diffABp_in_pivot_chart
  · rcases allowed with hA | hC
    · subst A; exact s.elim0
    · subst C; exact t.elim0
  · let ι : Bool → OriginalRoster A B C := (fun b => if b then .inl t else .inr (.inl s))
    have hι : Function.Injective ι := by
      intro u v H
      cases u <;> cases v <;> first | rfl | (simp [ι] at H)
    let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ := by
      intro u
      cases u
      · exact fun v i => (DiffBpAPhysical.x false v i : ℂ)
      · exact fun v i => (DiffBpAPhysical.x true v i : ℂ)
    let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := by
      intro u
      cases u
      · exact fun v j => (DiffBpAPhysical.y false v j : ℂ)
      · exact fun v j => (DiffBpAPhysical.y true v j : ℂ)
    have hQ :
        physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
          x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
          rosterSelected false true =
        physicalPairMatrix
          (fun g ν i => (DiffBpAPhysical.x g ν i : ℂ))
          (fun g ν j => (DiffBpAPhysical.y g ν j : ℂ))
          (fun g => physicalBlockChart (fun ν i => (DiffBpAPhysical.x g ν i : ℂ))
            (fun ν j => (DiffBpAPhysical.y g ν j : ℂ)) (DiffBpAPhysical.split g))
          DiffBpAPhysical.selected false true := by
      apply Matrix.ext
      intro row j
      rcases j with ⟨ν,k⟩
      cases row <;> rfl
    apply physical_pair_packet_extend ι hι false true rosterSelected
      (fun g => (originalRosterType g).split) x y
    exact hQ.symm ▸ DiffBpAPhysical.literal_diffBpA_in_pivot_chart
  · by_cases hne : s=t
    · subst t
      let ι (_ : Unit) : OriginalRoster A B C := .inr (.inl s)
      have hι : Function.Injective ι := fun _ _ _ => Subsingleton.elim _ _
      let x (u : Unit) : Fin (rosterR (ι u)) → Fin 6 → ℂ := fun v z => (SameBpPhysical.x false v z : ℂ)
      let y (u : Unit) : Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := fun v z => (SameBpPhysical.y false v z : ℂ)
      apply physical_pair_packet_extend ι hι () () rosterSelected
        (fun g => (originalRosterType g).split) x y
      let j (_ : Unit) : Bool := false
      have hj : Function.Injective j := fun _ _ _ => Subsingleton.elim _ _
      have H := physicalPair_restrict_labels j hj () () SameBpPhysical.selected
        (fun g v z => (SameBpPhysical.x g v z : ℂ))
        (fun g v z => (SameBpPhysical.y g v z : ℂ))
        (fun g => physicalBlockChart (fun v z => (SameBpPhysical.x g v z : ℂ))
          (fun v z => (SameBpPhysical.y g v z : ℂ)) (SameBpPhysical.split g))
      have hQ :
          physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
            x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
            rosterSelected () () =
          physicalPairMatrix (n := SameBpPhysical.n ∘ j) (r := SameBpPhysical.r ∘ j)
            (h := SameBpPhysical.h ∘ j)
            (fun g ν i => (SameBpPhysical.x (j g) ν i : ℂ))
            (fun g ν z => (SameBpPhysical.y (j g) ν z : ℂ))
            (fun g => physicalBlockChart (fun ν i => (SameBpPhysical.x (j g) ν i : ℂ))
              (fun ν z => (SameBpPhysical.y (j g) ν z : ℂ)) (SameBpPhysical.split (j g)))
            SameBpPhysical.selected () () := by
        apply Matrix.ext
        intro row p
        rcases p with ⟨ν,k⟩
        cases row <;> rfl
      exact hQ.symm ▸ (H ▸ SameBpPhysical.literal_sameBp_in_pivot_chart)
    · let ι : Bool → OriginalRoster A B C := (fun b => if b then .inr (.inl t) else .inr (.inl s))
      have hι : Function.Injective ι := by
        intro u v H
        cases u <;> cases v <;> first | rfl | (simp [ι] at H; first | exact (hne H).elim | exact (hne H.symm).elim)
      let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ := by
        intro u
        cases u
        · exact fun v i => (DiffBpBpPhysical.x false v i : ℂ)
        · exact fun v i => (DiffBpBpPhysical.x true v i : ℂ)
      let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := by
        intro u
        cases u
        · exact fun v j => (DiffBpBpPhysical.y false v j : ℂ)
        · exact fun v j => (DiffBpBpPhysical.y true v j : ℂ)
      have hQ :
          physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
            x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
            rosterSelected false true =
          physicalPairMatrix
            (fun g ν i => (DiffBpBpPhysical.x g ν i : ℂ))
            (fun g ν j => (DiffBpBpPhysical.y g ν j : ℂ))
            (fun g => physicalBlockChart (fun ν i => (DiffBpBpPhysical.x g ν i : ℂ))
              (fun ν j => (DiffBpBpPhysical.y g ν j : ℂ)) (DiffBpBpPhysical.split g))
            DiffBpBpPhysical.selected false true := by
        apply Matrix.ext
        intro row j
        rcases j with ⟨ν,k⟩
        cases row <;> rfl
      apply physical_pair_packet_extend ι hι false true rosterSelected
        (fun g => (originalRosterType g).split) x y
      exact hQ.symm ▸ DiffBpBpPhysical.literal_diffBpBp_in_pivot_chart
  · exact original_roster_BpC_pair s t
  · rcases allowed with hA | hC
    · subst A; exact t.elim0
    · subst C; exact s.elim0
  · let ι : Bool → OriginalRoster A B C := (fun b => if b then .inr (.inl t) else .inr (.inr s))
    have hι : Function.Injective ι := by
      intro u v H
      cases u <;> cases v <;> first | rfl | (simp [ι] at H)
    let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ := by
      intro u
      cases u
      · exact fun v i => (DiffCBpPhysical.x false v i : ℂ)
      · exact fun v i => (DiffCBpPhysical.x true v i : ℂ)
    let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := by
      intro u
      cases u
      · exact fun v j => (DiffCBpPhysical.y false v j : ℂ)
      · exact fun v j => (DiffCBpPhysical.y true v j : ℂ)
    have hQ :
        physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
          x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
          rosterSelected false true =
        physicalPairMatrix
          (fun g ν i => (DiffCBpPhysical.x g ν i : ℂ))
          (fun g ν j => (DiffCBpPhysical.y g ν j : ℂ))
          (fun g => physicalBlockChart (fun ν i => (DiffCBpPhysical.x g ν i : ℂ))
            (fun ν j => (DiffCBpPhysical.y g ν j : ℂ)) (DiffCBpPhysical.split g))
          DiffCBpPhysical.selected false true := by
      apply Matrix.ext
      intro row j
      rcases j with ⟨ν,k⟩
      cases row <;> rfl
    apply physical_pair_packet_extend ι hι false true rosterSelected
      (fun g => (originalRosterType g).split) x y
    exact hQ.symm ▸ DiffCBpPhysical.literal_diffCBp_in_pivot_chart
  · by_cases hne : s=t
    · subst t
      let ι (_ : Unit) : OriginalRoster A B C := .inr (.inr s)
      have hι : Function.Injective ι := fun _ _ _ => Subsingleton.elim _ _
      let x (u : Unit) : Fin (rosterR (ι u)) → Fin 6 → ℂ := fun v z => (SameCPhysical.x false v z : ℂ)
      let y (u : Unit) : Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := fun v z => (SameCPhysical.y false v z : ℂ)
      apply physical_pair_packet_extend ι hι () () rosterSelected
        (fun g => (originalRosterType g).split) x y
      let j (_ : Unit) : Bool := false
      have hj : Function.Injective j := fun _ _ _ => Subsingleton.elim _ _
      have H := physicalPair_restrict_labels j hj () () SameCPhysical.selected
        (fun g v z => (SameCPhysical.x g v z : ℂ))
        (fun g v z => (SameCPhysical.y g v z : ℂ))
        (fun g => physicalBlockChart (fun v z => (SameCPhysical.x g v z : ℂ))
          (fun v z => (SameCPhysical.y g v z : ℂ)) (SameCPhysical.split g))
      have hQ :
          physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
            x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
            rosterSelected () () =
          physicalPairMatrix (n := SameCPhysical.n ∘ j) (r := SameCPhysical.r ∘ j)
            (h := SameCPhysical.h ∘ j)
            (fun g ν i => (SameCPhysical.x (j g) ν i : ℂ))
            (fun g ν z => (SameCPhysical.y (j g) ν z : ℂ))
            (fun g => physicalBlockChart (fun ν i => (SameCPhysical.x (j g) ν i : ℂ))
              (fun ν z => (SameCPhysical.y (j g) ν z : ℂ)) (SameCPhysical.split (j g)))
            SameCPhysical.selected () () := by
        apply Matrix.ext
        intro row p
        rcases p with ⟨ν,k⟩
        cases row <;> rfl
      exact hQ.symm ▸ (H ▸ SameCPhysical.literal_sameC_in_pivot_chart)
    · let ι : Bool → OriginalRoster A B C := (fun b => if b then .inr (.inr t) else .inr (.inr s))
      have hι : Function.Injective ι := by
        intro u v H
        cases u <;> cases v <;> first | rfl | (simp [ι] at H; first | exact (hne H).elim | exact (hne H.symm).elim)
      let x : ∀ u : Bool, Fin (rosterR (ι u)) → Fin 6 → ℂ := by
        intro u
        cases u
        · exact fun v i => (DiffCCPhysical.x false v i : ℂ)
        · exact fun v i => (DiffCCPhysical.x true v i : ℂ)
      let y : ∀ u : Bool, Fin (rosterR (ι u)) → Fin (rosterN (ι u)) → ℂ := by
        intro u
        cases u
        · exact fun v j => (DiffCCPhysical.y false v j : ℂ)
        · exact fun v j => (DiffCCPhysical.y true v j : ℂ)
      have hQ :
          physicalPairMatrix (n := rosterN ∘ ι) (r := rosterR ∘ ι) (h := rosterH ∘ ι)
            x y (fun g => physicalBlockChart (x g) (y g) (originalRosterType (ι g)).split)
            rosterSelected false true =
          physicalPairMatrix
            (fun g ν i => (DiffCCPhysical.x g ν i : ℂ))
            (fun g ν j => (DiffCCPhysical.y g ν j : ℂ))
            (fun g => physicalBlockChart (fun ν i => (DiffCCPhysical.x g ν i : ℂ))
              (fun ν j => (DiffCCPhysical.y g ν j : ℂ)) (DiffCCPhysical.split g))
            DiffCCPhysical.selected false true := by
        apply Matrix.ext
        intro row j
        rcases j with ⟨ν,k⟩
        cases row <;> rfl
      apply physical_pair_packet_extend ι hι false true rosterSelected
        (fun g => (originalRosterType g).split) x y
      exact hQ.symm ▸ DiffCCPhysical.literal_diffCC_in_pivot_chart

#print axioms original_roster_pair_witnesses
end RectangularH3.FiveCorePoles.Cotangent
