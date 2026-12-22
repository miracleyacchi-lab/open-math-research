import CenteredFloorRound

namespace RectangularH3.Centered.FloorRoster
open Packet
variable {a r b c : ℕ}

def succ (i : Fin a) : Fin a :=
  ⟨if i.val+1 < a then i.val+1 else 0, by
    have := i.isLt
    split <;> omega⟩

def reverse (g : Fin a) (j : Fin (a-1)) : Fin a :=
  ⟨if j.val < g.val then g.val-(j.val+1) else g.val+a-(j.val+1), by
    have := g.isLt; have := j.isLt
    split <;> omega⟩

theorem reverse_inj (g : Fin a) : Function.Injective (reverse g) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change (if i.val < g.val then g.val-(i.val+1) else g.val+a-(i.val+1)) =
    (if j.val < g.val then g.val-(j.val+1) else g.val+a-(j.val+1)) at hh
  have := i.isLt; have := j.isLt; have := g.isLt
  split at hh <;> split at hh <;> omega

theorem reverse_excludes (g : Fin a) (j : Fin (a-1)) : reverse g j ≠ g := by
  intro h
  have hh := congrArg Fin.val h
  change (if j.val < g.val then g.val-(j.val+1) else g.val+a-(j.val+1)) = g.val at hh
  have := g.isLt; have := j.isLt
  split at hh <;> omega

theorem reverse_step (g : Fin a) (j k : Fin (a-1)) (h : k.val = j.val+1) :
    succ (reverse g k) = reverse g j := by
  apply Fin.ext
  have := g.isLt; have := j.isLt; have := k.isLt
  by_cases hj : j.val < g.val <;> by_cases hk : k.val < g.val <;>
    simp only [succ, reverse, hj, hk, if_true, if_false] <;> split <;> omega

theorem reverse_head (g : Fin a) (j : Fin (a-1)) (h : j.val = 0) :
    succ (reverse g j) = g := by
  apply Fin.ext
  have := g.isLt; have := j.isLt
  simp only [succ, reverse]
  split <;> split at * <;> omega

def bank (C : Round b r a) (g : Fin a) (ha : 2 ≤ a) (hn : C.next = succ)
    (hc : C.roster.n g + C.roster.n (reverse g ⟨0, by omega⟩) ≤ c) : Bank C g c := by
  let e : Fin (a-2+1) ≃ Fin (a-1) := finCongr (by omega)
  exact ⟨a-2, ⟨fun j => reverse g (e j), fun _ _ he => e.injective (reverse_inj g he)⟩,
    fun j => reverse_excludes g (e j),
    fun j => by
      change C.next (reverse g (e j.succ)) = reverse g (e j.castSucc)
      rw [hn]
      exact reverse_step g (e j.castSucc) (e j.succ) rfl,
    by
      change C.next (reverse g (e ⟨0, by omega⟩)) = g
      rw [hn]
      exact reverse_head g (e ⟨0, by omega⟩) rfl,
    hc⟩

#print axioms bank
end RectangularH3.Centered.FloorRoster
