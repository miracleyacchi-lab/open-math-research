import EarlySkeletonHall57
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

namespace RectangularH3.EarlyTransport46

noncomputable def leafChoices {T I : Type*} (A : T → Finset I) (c : ℕ)
    (t : T) : Finset (I × Fin c) := (A t) ×ˢ Finset.univ

theorem leafChoices_mem {T I : Type*} (A : T → Finset I) (c : ℕ) (t : T)
    (u : I × Fin c) : u ∈ leafChoices A c t ↔ u.1 ∈ A t := by
  simp only [leafChoices, Finset.mem_product, Finset.mem_univ, and_true]

theorem leafChoices_row {T I : Type*} (A : T → Finset I) {c : ℕ}
    (hc : 0<c) (t : T) (hr : 2≤(A t).card) : 2≤(leafChoices A c t).card := by
  rw [leafChoices, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  calc
    2 ≤ (A t).card := hr
    _ = (A t).card * 1 := (Nat.mul_one _).symm
    _ ≤ (A t).card * c := Nat.mul_le_mul_left _ hc

private theorem missed_not_member {T J : Type*} [Fintype T]
    (G : T → Finset J) (t : T) (j : J) (h : t∈missedRows G j) :
    j∉G t := by
  classical
  unfold missedRows at h
  exact (Finset.mem_filter.mp h).2

theorem leafChoices_col {T I : Type*} [Fintype T]
    (A : T → Finset I) (B : I → Finset T) (c : ℕ)
    (opp : ∀ t i, i∉A t → t∈B i) (hb : ∀ i, (B i).card≤2)
    (u : I × Fin c) : (missedRows (leafChoices A c) u).card≤2 := by
  classical
  have sub : missedRows (leafChoices A c) u ⊆ B u.1 := by
    intro t ht
    have hn : u∉leafChoices A c t := missed_not_member (leafChoices A c) t u ht
    exact opp t u.1 (fun hm => hn ((leafChoices_mem A c t u).mpr hm))
  exact (Finset.card_le_card sub).trans (hb u.1)

theorem match_leaf_product {T I : Type*} [Fintype T] [Fintype I]
    (A : T → Finset I) (B : I → Finset T) {c : ℕ} (hc : 0<c)
    (sz : Fintype.card T≤Fintype.card I*c)
    (row : ∀ t, 2≤(A t).card) (col : ∀ i, (B i).card≤2)
    (opp : ∀ t i, i∉A t → t∈B i) :
    ∃ f : T ↪ I × Fin c, ∀ t, (f t).1∈A t := by
  have hsize : Fintype.card T ≤ Fintype.card (I × Fin c) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using sz
  obtain ⟨f,hf⟩ := skeleton_hall (leafChoices A c) 2 hsize
    (fun t => leafChoices_row A hc t (row t)) (leafChoices_col A B c opp col)
  exact ⟨f, fun t => (leafChoices_mem A c t (f t)).mp (hf t)⟩

#print axioms match_leaf_product
end RectangularH3.EarlyTransport46
