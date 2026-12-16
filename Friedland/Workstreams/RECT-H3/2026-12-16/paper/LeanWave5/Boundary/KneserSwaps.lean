import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! An elementary finite swap lemma. If a record attached to an m-set agrees
across any disjointness edge and there are at least 2m+1 labels, the
record is constant. In particular an overlapping pair with distinct
pivot lines yields a disjoint pair with distinct pivot lines. -/
namespace RectangularH3.Gale
open Finset

variable {R V : Type*} [Fintype R] [DecidableEq R]

def Mset (R : Type*) (m : ℕ) := { s : Finset R // s.card = m }

theorem agree_small_union {m : ℕ} (hR : 2*m+1 ≤ Fintype.card R)
    (f : Mset R m → V)
    (h : ∀ s t : Mset R m, Disjoint s.val t.val → f s = f t)
    (s t : Mset R m) (hu : (s.val ∪ t.val).card ≤ m+1) : f s = f t := by
  have hc : m ≤ ((s.val ∪ t.val)ᶜ).card := by
    rw [card_compl]
    omega
  obtain ⟨q,hq,hqm⟩ := exists_subset_card_eq hc
  let q' : Mset R m := ⟨q,hqm⟩
  have hs : Disjoint s.val q := Finset.disjoint_left.mpr (fun a ha hb =>
    (Finset.mem_compl.mp (hq hb)) (Finset.mem_union_left _ ha))
  have ht : Disjoint t.val q := Finset.disjoint_left.mpr (fun a ha hb =>
    (Finset.mem_compl.mp (hq hb)) (Finset.mem_union_right _ ha))
  exact (h s q' hs).trans (h t q' ht).symm

theorem disjoint_forces_constant {m : ℕ} (hR : 2*m+1 ≤ Fintype.card R)
    (f : Mset R m → V)
    (h : ∀ s t : Mset R m, Disjoint s.val t.val → f s = f t)
    (s t : Mset R m) : f s = f t := by
  suffices H : ∀ k, ∀ s : Mset R m, (s.val \ t.val).card = k → f s = f t by
    exact H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hk
    by_cases hst : s.val ⊆ t.val
    · exact congrArg f (Subtype.ext (Finset.eq_of_subset_of_card_le hst
        (by rw [s.property,t.property])))
    have hts : ¬ t.val ⊆ s.val := fun hts =>
      hst (Finset.eq_of_subset_of_card_le hts (by rw [s.property,t.property])).symm.subset
    obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp hst
    obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp hts
    let S := insert j (s.val.erase i)
    have hjS : j ∉ s.val.erase i := fun hjS => hjn (Finset.mem_of_mem_erase hjS)
    have hS : S.card = m := by
      simpa only [S,card_insert_of_notMem hjS,card_erase_add_one hi] using s.property
    let q : Mset R m := ⟨S,hS⟩
    have hu : (s.val ∪ q.val).card ≤ m+1 := by
      have he : s.val ∪ q.val ⊆ insert j s.val := by
        intro z hz
        rcases Finset.mem_union.mp hz with hs|hq
        · exact Finset.mem_insert_of_mem hs
        · rcases Finset.mem_insert.mp hq with rfl|hz
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hz)
      exact (Finset.card_le_card he).trans_eq (by rw [card_insert_of_notMem hjn,s.property])
    have hd : q.val \ t.val ⊆ (s.val \ t.val).erase i := by
      intro z hz
      obtain ⟨hqs,hts⟩ := Finset.mem_sdiff.mp hz
      rcases Finset.mem_insert.mp hqs with rfl|hzs
      · exact (hts hj).elim
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzs).1,
          Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hzs,hts⟩⟩
    have hlt : (q.val \ t.val).card < k := by
      have hle := Finset.card_le_card hd
      have hm := card_erase_add_one (Finset.mem_sdiff.mpr ⟨hi,hin⟩)
      omega
    exact (agree_small_union hR f h s q hu).trans (ih _ hlt q rfl)

theorem distinct_gives_disjoint {m : ℕ} (hR : 2*m+1 ≤ Fintype.card R)
    (f : Mset R m → V) {s t : Mset R m} (hne : f s ≠ f t) :
    ∃ p q : Mset R m, Disjoint p.val q.val ∧ f p ≠ f q := by
  by_contra! H
  exact hne (disjoint_forces_constant hR f H s t)

#print axioms distinct_gives_disjoint
end RectangularH3.Gale
