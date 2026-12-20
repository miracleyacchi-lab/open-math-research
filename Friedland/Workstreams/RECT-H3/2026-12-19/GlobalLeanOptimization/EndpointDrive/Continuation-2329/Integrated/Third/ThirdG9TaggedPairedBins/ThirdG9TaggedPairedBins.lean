import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Fin.Rotate
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9

def taggedStarMass {S : Type*} (weight : S → ℕ) (xs : List S) : ℕ :=
  (xs.map weight).sum

/-- Complete integer allocation with the actual labels retained. -/
def TaggedStarsComplete {S : Type*} (weight : S → ℕ) (xs : List S) : Prop :=
  ∀ k ≤ taggedStarMass weight xs,
    ∃ l r : List S, xs.Perm (l ++ r) ∧ taggedStarMass weight l = k

theorem tagged_star_mass_perm {S : Type*} (w : S → ℕ) {l r : List S}
    (h : l.Perm r) : taggedStarMass w l = taggedStarMass w r := by
  induction h with
  | nil => rfl
  | cons _ _ ih =>
    simp only [taggedStarMass, List.map_cons, List.sum_cons] at *
    omega
  | swap a b l =>
    simp only [taggedStarMass, List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tagged_star_complete_cons {S : Type*} (w : S → ℕ) {x : S} {xs : List S}
    (h : TaggedStarsComplete w xs) (hx : w x ≤ taggedStarMass w xs + 1) :
    TaggedStarsComplete w (x :: xs) := by
  intro k hk
  change k ≤ w x + taggedStarMass w xs at hk
  by_cases hsmall : k ≤ taggedStarMass w xs
  · obtain ⟨l,r,hp,hl⟩ := h k hsmall
    exact ⟨l,x::r,(hp.cons x).trans List.perm_middle.symm,hl⟩
  · obtain ⟨l,r,hp,hl⟩ := h (k-w x) (by omega)
    refine ⟨x::l,r,hp.cons x,?_⟩
    change w x + taggedStarMass w l = k
    omega

/-- A whole untouched donor, whose trimmed mass is at least t−2, fills
all remaining integral gaps left by adding stars of weight at most t−1. -/
theorem tagged_star_complete_whole_donor {S : Type*} (w : S → ℕ)
    (q xs : List S) (t : ℕ)
    (hq : TaggedStarsComplete w q) (hsize : t-2 ≤ taggedStarMass w q)
    (hbound : ∀ x ∈ xs, w x ≤ t-1) :
    TaggedStarsComplete w (xs ++ q) := by
  induction xs with
  | nil => exact hq
  | cons x xs ih =>
    have hb : ∀ y ∈ xs, w y ≤ t-1 := fun y hy =>
      hbound y (List.mem_cons_of_mem x hy)
    apply tagged_star_complete_cons w (ih hb)
    have h := hbound x List.mem_cons_self
    simp only [taggedStarMass, List.map_append,List.sum_append] at *
    omega

/-- Split one original odd-D paired bin after reserving its last unit star.
The permutation and Disjoint assertions rule out counting the same
physical donor-star label on both recipients. -/
theorem paired_bin_split_after_bridge_reservation {S : Type*}
    (w : S → ℕ) (bridge : S) (whole rest : List S) (t H : ℕ)
    (hb : w bridge = 1) (hN : (bridge :: (rest ++ whole)).Nodup)
    (hTot : taggedStarMass w (bridge :: (rest ++ whole)) = 2*H+1)
    (hWhole : TaggedStarsComplete w whole) (hSize : t-2 ≤ taggedStarMass w whole)
    (hRest : ∀ x ∈ rest, w x ≤ t-1) :
    ∃ l r : List S,
      (bridge :: (rest ++ whole)).Perm (bridge :: (l ++ r)) ∧
      taggedStarMass w l = H ∧ taggedStarMass w r = H ∧
      l.Disjoint r ∧ bridge ∉ l ∧ bridge ∉ r := by
  have hp := tagged_star_complete_whole_donor w whole rest t hWhole hSize hRest
  have hsum : taggedStarMass w (rest ++ whole) = 2*H := by
    change w bridge + taggedStarMass w (rest ++ whole) = _ at hTot
    omega
  obtain ⟨l,r,hm,hl⟩ := hp H (by omega)
  have hmass := tagged_star_mass_perm w hm
  simp only [taggedStarMass, List.map_append, List.sum_append] at hmass hsum hl
  have hr : taggedStarMass w r = H := by dsimp [taggedStarMass]; omega
  have hAll := (hm.cons bridge).nodup hN
  obtain ⟨hbmem,hpair⟩ := List.nodup_cons.mp hAll
  exact ⟨l,r,hm.cons bridge,hl,hr,hpair.disjoint,
    fun h => hbmem (List.mem_append_left _ h),
    fun h => hbmem (List.mem_append_right _ h)⟩

/-- Translate reserved whole-block labels by the literal cyclic pairing.
Each source is used once; each incoming bridge is clean for its recipient
bin because the reserved donor lies wholly in a different bin. -/
theorem paired_bin_cyclic_clean {S : Type*} {k : ℕ} (hk : 2≤k)
    (reserved : Fin k ↪ S) (touches : Fin k → S → Prop)
    (hwhole : ∀ i j, i≠j → ¬ touches j (reserved i)) :
    ∃ incoming : Fin k ↪ S,
      (∀ j, incoming j = reserved (finRotate k j)) ∧
      ∀ j, ¬ touches j (incoming j) := by
  refine ⟨(finRotate k).toEmbedding.trans reserved,fun _ => rfl,?_⟩
  intro j
  have hne : finRotate k j ≠ j := by
    let _ : NeZero k := ⟨by omega⟩
    rw [finRotate_apply]
    intro he
    have he' : j + 1 = j + 0 := he.trans (add_zero j).symm
    have hf : (1 : Fin k) = 0 := add_left_cancel he'
    have hv := congrArg Fin.val hf
    change 1 % k = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
    omega
  exact hwhole _ _ hne

#print axioms paired_bin_split_after_bridge_reservation
#print axioms paired_bin_cyclic_clean
end RectangularH3.ThirdG9
