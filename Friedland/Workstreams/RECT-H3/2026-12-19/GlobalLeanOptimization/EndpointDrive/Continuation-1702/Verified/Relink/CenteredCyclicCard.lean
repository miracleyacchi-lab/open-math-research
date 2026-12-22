import CenteredCyclicAcceptance

namespace RectangularH3.Centered.FloorRoster
open Packet
noncomputable section
variable {a b c r : ℕ}

theorem sum_size (ha : 0 < a) : (∑ i : Fin a, size r i) = r := by
  have h : ∀ n, n ≤ a → (∑ i : Fin n, (offset a r (i.val+1)-offset a r i.val))
      = offset a r n := by
    intro n
    induction n with
    | zero => simp [offset]
    | succ n ih =>
      intro hn
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hm := offset_mono a r (Nat.le_succ n)
      exact Nat.add_sub_of_le hm
  simpa [size,offset,ha.ne'] using h a le_rfl

/-- Complete reverse traversal, not just injective, on the complement
of the two head groups. -/
def outsideEquiv (g : Fin a) (ha : 2 ≤ a) :
    Fin (a-2) ≃ {i : Fin a // i ≠ g ∧ i ≠ reverse g ⟨0,by omega⟩} := by
  refine Equiv.ofBijective (fun j => ⟨reverse g ⟨j.val+1, by have := j.isLt; omega⟩,
    reverse_excludes _ _, fun he => ?_⟩) ⟨?_,?_⟩
  · have hh := congrArg Fin.val (reverse_inj g he)
    change j.val+1 = 0 at hh
    omega
  · intro j k he
    have hh := congrArg Fin.val (reverse_inj g (congrArg Subtype.val he))
    apply Fin.ext
    change j.val+1=k.val+1 at hh
    omega
  · intro i
    have hi := i.val.isLt
    have hg := g.isLt
    have hd : i.val.val ≠ g.val := fun h => i.property.1 (Fin.ext h)
    let j : Fin (a-1) := ⟨if i.val.val < g.val then g.val-i.val.val-1
      else g.val+a-i.val.val-1, by dsimp; split <;> omega⟩
    have hr : reverse g j = i.val := by
      apply Fin.ext
      change (if j.val < g.val then g.val-(j.val+1) else g.val+a-(j.val+1)) = i.val.val
      dsimp [j]
      split <;> split <;> omega
    have hj : 0 < j.val := by
      by_contra h
      have hzero : j = ⟨0,by omega⟩ := Fin.ext (by change j.val = 0; omega)
      rw [hzero] at hr
      exact i.property.2 hr.symm
    refine ⟨⟨j.val-1,by have := j.isLt; omega⟩,Subtype.ext ?_⟩
    exact (congrArg (reverse g) (Fin.ext (by change j.val-1+1 = j.val; omega))).trans hr

theorem sum_outside (g : Fin a) (ha : 2 ≤ a) :
    (∑ j : Fin (a-2), size r (reverse g ⟨j.val+1,by have := j.isLt; omega⟩)) =
      r-size r g-size r (reverse g ⟨0,by omega⟩) := by
  classical
  let q := reverse g ⟨0,by omega⟩
  have hq : q ≠ g := reverse_excludes _ _
  let f : Fin a → ℕ := size r
  have hu : (∑ i : Fin a, f i) = r := sum_size (by omega)
  have he := Fintype.sum_equiv (outsideEquiv g ha)
    (fun j => f (reverse g ⟨j.val+1,by have := j.isLt; omega⟩))
    (fun i => f i.val) (fun _ => rfl)
  rw [he]
  change (∑ i : {i : Fin a // i ≠ g ∧ i ≠ q}, f i.val) = r - f g - f q
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin a => i ≠ g ∧ i ≠ q)
    (fun _ => by simp) f]
  have hs : (Finset.univ.filter fun i : Fin a => i ≠ g ∧ i ≠ q) =
      (Finset.univ.erase g).erase q := by ext x; simp [and_comm]
  rw [hs]
  have hgmem : g ∈ (Finset.univ : Finset (Fin a)) := Finset.mem_univ _
  have hqmem : q ∈ (Finset.univ : Finset (Fin a)).erase g := by simp [hq]
  have h1 := Finset.sum_erase_add Finset.univ f hgmem
  have h2 := Finset.sum_erase_add (Finset.univ.erase g) f hqmem
  change (∑ i ∈ Finset.univ.erase g, f i) + f g = _ at h1
  change (∑ i ∈ (Finset.univ.erase g).erase q, f i) + f q = _ at h2
  rw [hu] at h1
  change _ = r-f g-f q
  omega

theorem Plan.cyclic_label_card (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c) (g : Fin a) :
    Fintype.card (Bank.SlotMap.Label (D.cyclicBanks ha hn hc g)) =
      r-size r g-size r (reverse g ⟨0,by omega⟩) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_outside g (by omega)

#print axioms Plan.cyclic_label_card
end
end RectangularH3.Centered.FloorRoster
