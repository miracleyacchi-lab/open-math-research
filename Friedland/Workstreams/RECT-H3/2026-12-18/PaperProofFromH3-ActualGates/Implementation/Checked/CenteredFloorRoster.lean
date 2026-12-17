import CenteredLabelGrid

namespace RectangularH3.Centered.FloorRoster
open Packet
variable {a r : ℕ}

def offset (a r i : ℕ) := i*r/a
def size (r : ℕ) (i : Fin a) := offset a r (i.val+1)-offset a r i.val

theorem offset_mono (a r : ℕ) : Monotone (offset a r) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right r h)

def block (ha : 0 < a) (i : Fin a) : Fin (size r i) ↪ Fin r :=
  ⟨fun j => ⟨offset a r i.val + j.val, by
    have hj := j.isLt
    have hle := offset_mono a r (Nat.le_succ i.val)
    have htop := offset_mono a r (Nat.succ_le_of_lt i.isLt)
    have hz : offset a r a = r := by simp [offset,ha.ne']
    rw [hz] at htop
    simp only [Nat.succ_eq_add_one] at hle htop
    unfold size at hj
    omega⟩, fun _ _ h => Fin.ext (by
      have he := congrArg Fin.val h
      exact Nat.add_left_cancel he)⟩

def owner (hr : 0 < r) (l : Fin r) (ha : 0 < a) : Fin a :=
  ⟨(a*(l.val+1)-1)/r, by
    apply (Nat.div_lt_iff_lt_mul hr).2
    have h := Nat.mul_le_mul_left a (Nat.succ_le_of_lt l.isLt)
    have hp : 0 < a*(l.val+1) := Nat.mul_pos ha (Nat.succ_pos _)
    simp only [Nat.succ_eq_add_one] at h
    omega⟩

theorem owner_block (ha : 0 < a) (hr : 0 < r) (i : Fin a) (j : Fin (size r i)) :
    owner hr (block ha i j) ha = i := by
  apply Fin.ext
  let x := offset a r i.val
  let z := offset a r (i.val+1)
  have h1 : i.val*r < (x+1)*a := (Nat.div_lt_iff_lt_mul ha).1 (Nat.lt_succ_self x)
  have h2 : z*a ≤ (i.val+1)*r := Nat.div_mul_le_self _ _
  have hj := j.isLt
  change j.val < z - x at hj
  have hu : x+j.val+1 ≤ z := by omega
  have hl : (x+1)*a ≤ (x+j.val+1)*a := Nat.mul_le_mul_right a (by omega)
  have hh : (x+j.val+1)*a ≤ z*a := Nat.mul_le_mul_right a hu
  change (a*(x+j.val+1)-1)/r = i.val
  apply le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hr).2
    rw [Nat.mul_comm a (x+j.val+1)]
    have hp : 0 < (x+j.val+1)*a := Nat.mul_pos (Nat.succ_pos _) ha
    simp only [Nat.succ_eq_add_one]
    omega
  · apply (Nat.le_div_iff_mul_le hr).2
    rw [Nat.mul_comm a (x+j.val+1)]
    omega

/-- Original consecutive floor-difference owner blocks, for arbitrary
positive axes and rank. No owner array or enumeration is needed. -/
def make (ha : 0 < a) (hr : 0 < r) : Roster a r where
  n := size r
  block := block ha
  owner := fun l => owner hr l ha
  owner_eq := owner_block ha hr
  disjoint := by
    intro i j h u v he
    exact h ((owner_block ha hr i u).symm.trans
      ((congrArg (fun l => owner hr l ha) he).trans (owner_block ha hr j v)))
  ordered := by
    intro i j l h
    change offset a r i.val+j.val < offset a r i.val+l.val
    exact Nat.add_lt_add_left h _

#print axioms make
end RectangularH3.Centered.FloorRoster
