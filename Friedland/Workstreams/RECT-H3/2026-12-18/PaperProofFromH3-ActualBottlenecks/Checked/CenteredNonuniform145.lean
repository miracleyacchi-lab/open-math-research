import CenteredUniform

namespace RectangularH3.Centered.FloorRoster
open Packet
noncomputable section
variable {a b c r : ℕ}

def allPrimaryPlan145 (ha : 4 ≤ a) (hr : 0 < r)
    (hb : ∀ i : Fin a, size r i < b)
    (hw : ∀ i j : Fin a, b ≤ size r i + size r j) : Plan a b r where
  ha := by omega
  hr := hr
  next := succ
  primary := fun i => succ (succ i)
  secondary := fun i => succ (succ (succ i))
  tail := fun _ => 0
  diff := fun i => size r i + size r (succ i) - b
  mask := fun _ => 0
  tailFits := fun _ => Nat.zero_le _
  debt := by
    intro i
    have hi := hw i (succ i)
    have hs := hb (succ i)
    omega
  protectedCore := by
    intro i
    have hi := hw i (succ i)
    have hs := hb (succ i)
    omega
  protectedTail := fun _ => Nat.zero_le _
  width := by intro i j; have := hw i j; omega
  sizeFits := fun i => (hb i).le

theorem allPrimaryGrid145 (ha : 4 ≤ a) (hr : 0 < r)
    (hb : ∀ i : Fin a, size r i < b)
    (hw : ∀ i j : Fin a, b ≤ size r i + size r j)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hall : ∀ g : Fin a,
      let i := reverse g ⟨1, by omega⟩
      let j := reverse g ⟨2, by omega⟩
      let e := c - (size r g + size r (reverse g ⟨0, by omega⟩))
      let k := b - size r g
      let d := fun s => size r s + size r (succ s) - b
      size r i + size r j ≤ e ∧ d i < k ∧ d j < k ∧
        e*k - (r - size r g - size r (reverse g ⟨0, by omega⟩)) ≤ size r i*d i) :
    GridSpan a b c r := by
  let D := allPrimaryPlan145 ha hr hb hw
  have hn : D.next = succ := rfl
  have hp (g : Fin a) : size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e :=
    (Nat.le_add_right _ _).trans (hall g).1
  have hs (g : Fin a) : size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e :=
    (Nat.le_add_left _ _).trans (hall g).1
  refine D.grid_of_separated_numerical ha hn hc hp hs
    (fun g => (hall g).1) (fun g => ⟨(hall g).2.1,(hall g).2.2.1⟩) ?_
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
  exact (hall g).2.2.2.trans (Nat.le_add_right _ _)

#print axioms allPrimaryGrid145
end
end RectangularH3.Centered.FloorRoster
