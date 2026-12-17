import CenteredNonuniform145

namespace RectangularH3.Centered.Histogram
variable {m n e k d : ℕ}

/-- The secondary packet consumes at most one per slot. Large enough
capacity permits overlap; otherwise use the already checked disjoint budget. -/
theorem oneWeightCapacity146
    (hm : m ≤ e) (hn : n ≤ e) (hd : d < k)
    (hroom : m+n ≤ e ∨ d+2≤k) (t : ℕ) (ht : t ≤ k+1) :
    paddedCount e (fun _ : Fin m => d+1) t +
      paddedCount e (fun _ : Fin n => 1) (k+1-t) ≤ e := by
  rcases hroom with hs | hs
  · exact separated_capacity _ _ hs (fun _ => by omega) (fun _ => by omega) t ht
  · have bound {l} (hl : l ≤ e) (v : Fin l → ℕ) (s : ℕ) : paddedCount e v s ≤ e := by
      by_cases h : s = 0
      · simp [paddedCount,h]
      · rw [paddedCount,if_neg h]
        exact ((Finset.card_le_univ _).trans_eq (Fintype.card_fin l)).trans hl
    have empty {l v s : ℕ} (hh : v < s) :
        paddedCount e (fun _ : Fin l => v) s = 0 := by
      rw [paddedCount,if_neg (by omega : s ≠ 0)]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (Nat.not_le_of_lt hh) (mem_above.mp hi)
    by_cases hsec : 1 < k+1-t
    · rw [empty hsec,Nat.add_zero]
      exact bound hm _ _
    · rw [empty (by omega : d+1 < t),Nat.zero_add]
      exact bound hn _ _
end RectangularH3.Centered.Histogram

namespace RectangularH3.Centered.FloorRoster
open Packet Histogram
noncomputable section
variable {a b c r : ℕ}

theorem allPrimaryOverlapGrid146 (ha : 4 ≤ a) (hr : 0 < r)
    (hb : ∀ i : Fin a, size r i < b)
    (hw : ∀ i j : Fin a, b ≤ size r i + size r j)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hall : ∀ g : Fin a,
      let i := reverse g ⟨1, by omega⟩
      let j := reverse g ⟨2, by omega⟩
      let e := c - (size r g + size r (reverse g ⟨0, by omega⟩))
      let k := b - size r g
      let d := fun s => size r s + size r (succ s) - b
      size r i ≤ e ∧ size r j ≤ e ∧ d i < k ∧ (size r i+size r j≤e ∨ d i+2≤k) ∧
        e*k - (r - size r g - size r (reverse g ⟨0, by omega⟩)) ≤ size r i*d i) :
    GridSpan a b c r := by
  let D := allPrimaryPlan145 ha hr hb hw
  have hn : D.next = succ := rfl
  have hp (g : Fin a) : size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e :=
    (hall g).1
  have hs (g : Fin a) : size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e :=
    (hall g).2.1
  have firstWeight (g : Fin a) (v : Fin (size r (reverse g ⟨1,by omega⟩))) :
      (D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint (reverse g ⟨1,by omega⟩)) v =
        D.diff (reverse g ⟨1,by omega⟩)+1 := by
    let i := reverse g ⟨1,by omega⟩
    have hh : succ (succ i) = g :=
      (congrArg succ (reverse_step g ⟨0,by omega⟩ ⟨1,by omega⟩ rfl)).trans
        (reverse_head g ⟨0,by omega⟩ rfl)
    have hpaint : D.paint i = (fun _ => g.val) := by
      funext j
      change (if (0 : ℕ).testBit j then _ else (succ (succ i)).val) = _
      simp [hh]
    change (D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint i) v = _
    rw [hpaint]
    change rawWeight (fun _ => g.val) _ (D.diff i) g.val _ = _
    rw [rawWeight_const, Nat.add_comm]
  have secondWeight (g : Fin a) (v : Fin (size r (reverse g ⟨2,by omega⟩))) :
      (D.cyclicPairs ha hn hc hp hs g).secondaryWeight (D.paint (reverse g ⟨2,by omega⟩)) v = 1 := by
    let j := reverse g ⟨2,by omega⟩
    let h := reverse g ⟨0,by omega⟩
    have hh : succ (succ j) = h :=
      (congrArg succ (reverse_step g ⟨1,by omega⟩ ⟨2,by omega⟩ rfl)).trans
        (reverse_step g ⟨0,by omega⟩ ⟨1,by omega⟩ rfl)
    have hpaint : D.paint j = (fun _ => h.val) := by
      funext w
      change (if (0 : ℕ).testBit w then _ else (succ (succ j)).val) = _
      simp [hh]
    have hneq : h.val ≠ g.val := fun he => reverse_excludes g ⟨0,by omega⟩ (Fin.ext he)
    have raw (k v t : ℕ) : rawColor (fun _ => h.val) k v t = h.val := by
      unfold rawColor
      split <;> simp
    change (D.cyclicPairs ha hn hc hp hs g).secondaryWeight (D.paint j) v = _
    rw [hpaint]
    change rawWeight (fun _ => h.val) _ _ g.val _ = _
    simp [rawWeight, raw, hneq]
  refine D.grid_of_numerical_masks ha hn hc hp hs ?_ ?_
  · intro g t ht
    have hfirst : (D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint (reverse g ⟨1,by omega⟩)) =
        fun _ => D.diff (reverse g ⟨1,by omega⟩)+1 := funext (firstWeight g)
    have hsecond : (D.cyclicPairs ha hn hc hp hs g).secondaryWeight (D.paint (reverse g ⟨2,by omega⟩)) =
        fun _ => 1 := funext (secondWeight g)
    rw [hfirst,hsecond]
    exact oneWeightCapacity146 (hp g) (hs g) (hall g).2.2.1 (hall g).2.2.2.1 t ht
  intro g
  let i := reverse g ⟨1, by omega⟩
  let d := size r i + size r (succ i) - b
  have hweight (v : Fin (size r i)) :
      (D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint i) v - 1 = d := by
    have hh : succ (succ i) = g :=
      (congrArg succ (reverse_step g ⟨0,by omega⟩ ⟨1,by omega⟩ rfl)).trans
        (reverse_head g ⟨0,by omega⟩ rfl)
    have hpaint : D.paint i = (fun _ => g.val) := by
      funext j
      change (if (0 : ℕ).testBit j then _ else (succ (succ i)).val) = _
      simp [hh]
    rw [hpaint]
    change rawWeight (fun _ => g.val) _ d g.val _ - 1 = _
    rw [rawWeight_const]
    omega
  have hsum : (Finset.sum Finset.univ (fun v =>
      (D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint i) v - 1)) = size r i * d := by
    rw [show (Finset.sum Finset.univ (fun v =>
      (D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint i) v - 1)) =
        (Finset.sum (Finset.univ : Finset (Fin (size r i))) (fun _ => d)) from
          Finset.sum_congr rfl (fun v _ => hweight v)]
    simp
  erw [hsum]
  exact (hall g).2.2.2.2.trans (Nat.le_add_right _ _)

#print axioms allPrimaryOverlapGrid146
end
end RectangularH3.Centered.FloorRoster
