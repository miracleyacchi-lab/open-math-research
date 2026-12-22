import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import SixOneActualRosterLabels
namespace RectangularH3.FirstAxes.SixOne

abbrev ActualD1Removed (k s : ℕ) (g : Fin 6) :=
  Fin (d1ActualM k s g) ⊕ (Fin (d1ActualM k s (g+5)) ⊕ Fin (d1ActualM k s (g+4)))

def actualD1RemovedEmbed (k s : ℕ) (g : Fin 6) :
    ActualD1Removed k s g ↪ ActualD1Label k s where
  toFun p := p.elim (fun l => ⟨g,l⟩)
    (fun q => q.elim (fun l => ⟨g+5,l⟩) (fun l => ⟨g+4,l⟩))
  inj' := by
    have h1 : g ≠ g+5 := fun h => (by decide : (0:Fin 6) ≠ 5)
      (add_left_cancel (show g+0=g+5 by rw [add_zero]; exact h))
    have h2 : g ≠ g+4 := fun h => (by decide : (0:Fin 6) ≠ 4)
      (add_left_cancel (show g+0=g+4 by rw [add_zero]; exact h))
    have h3 : g+5 ≠ g+4 := fun h => (by decide : (5:Fin 6) ≠ 4) (add_left_cancel h)
    rintro (x|x|x) (y|y|y) h
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · exact False.elim (h1 (congrArg Sigma.fst h))
    · exact False.elim (h2 (congrArg Sigma.fst h))
    · exact False.elim (h1 (congrArg Sigma.fst h).symm)
    · exact congrArg (Sum.inr ∘ Sum.inl) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · exact False.elim (h3 (congrArg Sigma.fst h))
    · exact False.elim (h2 (congrArg Sigma.fst h).symm)
    · exact False.elim (h3 (congrArg Sigma.fst h).symm)
    · exact congrArg (Sum.inr ∘ Sum.inr) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem actualD1Removed_range (k s : ℕ) (g : Fin 6) :
    Set.range (actualD1RemovedEmbed k s g) =
      {l | l.1=g ∨ l.1+1=g ∨ l.1+2=g} := by
  have e1 (i : Fin 6) : i+1=g ↔ i=g+5 := by
    rw [show (5:Fin 6) = -1 by decide, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  have e2 (i : Fin 6) : i+2=g ↔ i=g+4 := by
    rw [show (4:Fin 6) = -2 by decide, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  ext ⟨i,l⟩
  change (∃ q, actualD1RemovedEmbed k s g q = ⟨i,l⟩) ↔ i=g ∨ i+1=g ∨ i+2=g
  rw [e1,e2]
  constructor
  · rintro ⟨q,hq⟩
    have h := congrArg Sigma.fst hq
    rcases q with q|q|q
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl|rfl|rfl)
    · exact ⟨Sum.inl l,rfl⟩
    · exact ⟨Sum.inr (Sum.inl l),rfl⟩
    · exact ⟨Sum.inr (Sum.inr l),rfl⟩

theorem actualD1Removed_card {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (g : Fin 6) :
    Fintype.card (ActualD1Removed k s g) =
      2*(3*k+s)-1 + (if g.val%2=0 then 1 else 0) := by
  simp only [ActualD1Removed,Fintype.card_sum,Fintype.card_fin]
  rw [← add_assoc,d1ActualRemovedCapacity hk hs g]

noncomputable def actualD1ThirdFrameIndex {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7) (g : Fin 6) :
    Fin (2*(3*k+s)+U-1) ≃
      ActualD1Removed k s g ⊕ Fin (U - (if g.val%2=0 then 1 else 0)) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_sum,actualD1Removed_card hk hs]
    split_ifs <;> omega)

def actualD1A_packet {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3) :
    Fin (d1ActualPA k s i) ↪ ActualD1Label k s where
  toFun j := ⟨actualD1EvenOwner i,
    (finCongr (actualD1EvenOwner_M k s i)).symm
      (d1ActualPacketPartition k s hk i (Sum.inl j))⟩
  inj' := by
    intro j j' h
    have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Sum.inl.inj ((d1ActualPacketPartition k s hk i).injective
      ((finCongr (actualD1EvenOwner_M k s i)).symm.injective he))

def actualD1B_packet {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3) :
    Fin (d1ActualPB k s i) ↪ ActualD1Label k s where
  toFun j := ⟨actualD1EvenOwner i,
    (finCongr (actualD1EvenOwner_M k s i)).symm
      (d1ActualPacketPartition k s hk i (Sum.inr j))⟩
  inj' := by
    intro j j' h
    have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Sum.inr.inj ((d1ActualPacketPartition k s hk i).injective
      ((finCongr (actualD1EvenOwner_M k s i)).symm.injective he))

theorem actualD1A_packet_exterior {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (d1ActualPA k s i)) :
    actualD1A_packet hk i j ∉ Set.range (actualD1RemovedEmbed k s (d1ActualA i)) := by
  rw [actualD1Removed_range]
  change ¬(actualD1EvenOwner i = d1ActualA i ∨
    actualD1EvenOwner i + 1 = d1ActualA i ∨ actualD1EvenOwner i + 2 = d1ActualA i)
  exact (by decide : ∀ q : Fin 3, ¬(actualD1EvenOwner q = d1ActualA q ∨
    actualD1EvenOwner q + 1 = d1ActualA q ∨ actualD1EvenOwner q + 2 = d1ActualA q)) i

theorem actualD1B_packet_exterior {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (d1ActualPB k s i)) :
    actualD1B_packet hk i j ∉ Set.range (actualD1RemovedEmbed k s (d1ActualB i)) := by
  rw [actualD1Removed_range]
  change ¬(actualD1EvenOwner i = d1ActualB i ∨
    actualD1EvenOwner i + 1 = d1ActualB i ∨ actualD1EvenOwner i + 2 = d1ActualB i)
  exact (by decide : ∀ q : Fin 3, ¬(actualD1EvenOwner q = d1ActualB q ∨
    actualD1EvenOwner q + 1 = d1ActualB q ∨ actualD1EvenOwner q + 2 = d1ActualB q)) i

theorem actualD1Exterior_card {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (g : Fin 6) :
    Fintype.card {l : ActualD1Label k s // l ∉ Set.range (actualD1RemovedEmbed k s g)} =
      2*(3*k+s) - (if g.val%2=0 then 1 else 0) := by
  classical
  rw [Fintype.card_subtype_compl]
  have he : Fintype.card (Set.range (actualD1RemovedEmbed k s g)) =
      Fintype.card (ActualD1Removed k s g) :=
    (Fintype.card_congr (actualD1RemovedEmbed k s g).toEquivRange).symm
  rw [actualD1Label_card hk hs,he,actualD1Removed_card hk hs]
  split_ifs <;> omega
end RectangularH3.FirstAxes.SixOne
