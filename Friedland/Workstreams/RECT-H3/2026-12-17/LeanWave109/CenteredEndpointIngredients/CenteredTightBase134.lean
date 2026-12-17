import CenteredRoster129

/-! The first tight paired CENTERED record, not a theorem about
all finite records. This binds the raw labels to the paper's floor
rounding, and computes colors directly from its mask bits. -/
namespace RectangularH3.Centered.Tight
open Packet Bank
abbrev A := Fin 25
abbrev R := Fin 407
def M (i : A) : ℕ := (i.val+1)*407/25 - i.val*407/25
def offset (i : A) : ℕ := i.val*407/25
def owner (l : R) : A := ⟨(25*(l.val+1)-1)/407, by have := l.isLt; omega⟩
def block (i : A) : Fin (M i) ↪ R :=
  ⟨fun j => ⟨offset i + j.val, by have := i.isLt; have := j.isLt; unfold M at *; unfold offset; omega⟩,
    fun _ _ h => Fin.ext (by have hh := congrArg Fin.val h; change _ + _ = _ + _ at hh; omega)⟩
theorem block_owner (i : A) (j : Fin (M i)) : owner (block i j) = i := by
  apply Fin.ext
  have := j.isLt
  change (25*(offset i+j.val+1)-1)/407=i.val
  unfold M at *; unfold offset; omega
theorem blocks_disjoint (i j : A) (h : i ≠ j) (u : Fin (M i)) (v : Fin (M j)) :
    block i u ≠ block j v := by
  intro e
  exact h ((block_owner i u).symm.trans ((congrArg owner e).trans (block_owner j v)))
def roster : Roster 25 407 :=
  ⟨M,block,blocks_disjoint, (fun _ _ _ h => show (_ + _) < (_ + _) from Nat.add_lt_add_left h _),
    owner,block_owner⟩
def next (i : A) : A := ⟨(i.val+1)%25, Nat.mod_lt _ (by decide)⟩
def tailLen (i : A) : ℕ := (#[7,7,6,8,7,7,6,8,7,6,8,7,7,7,8,7,7,8,7,7,7,8,7,7,8] : Array Nat)[i.val]!
def mask (i : A) : ℕ := (#[28792,30846,47352,125176,53360,30844,12536,61680,60542,28924,129208,28784,27772,47352,119032,48254,62716,129272,53368,48252,63736,127096,31358,56572,121084] : Array Nat)[i.val]!
def depth (i : A) := M i + M (next i) - 25
def coreLen (i : A) := M i-tailLen i
def localIndex (l : R) : ℕ := l.val - offset (owner l)
def isTail (l : R) : Bool := decide (coreLen (owner l) ≤ localIndex l)
def color (l : R) : A :=
  let i := owner l
  let p := next (next i)
  if (mask i).testBit (localIndex l) then next p else p
theorem local_eq (i : A) (j : Fin (M i)) :
    localIndex (block i j) = j.val := by
  unfold localIndex
  rw [block_owner]
  change offset i + j.val - offset i = j.val
  omega
theorem bound_M (i : A) : 16 ≤ M i ∧ M i ≤ 17 := by unfold M; omega
set_option maxHeartbeats 1600000 in
theorem packet_data : ∀ i : A, tailLen i ≤ M i ∧
    M i = (25-M (next i)) + depth i ∧ depth i < coreLen i ∧ tailLen i ≤ depth i := by
  decide
def round : Round 25 407 25 where
  roster := roster
  next := next
  core := coreLen
  tail := tailLen
  diff := depth
  color := color
  isTail := isTail
  split := by intro i; have h := (packet_data i).1; change M i = M i-tailLen i+tailLen i; omega
  debt := fun i => (packet_data i).2.1
  core_cap := fun i => (packet_data i).2.2.1
  tail_cap := fun i => (packet_data i).2.2.2
  color_tail := by
    intro i j
    change Fin (M i) at j
    change isTail (block i j) = decide (coreLen i ≤ j.val)
    unfold isTail
    rw [local_eq,block_owner]
  width := by intro i j; change 25-M i ≤ M j; have := (bound_M i).1; have := (bound_M j).1; omega
  size := fun i => (bound_M i).2.trans (by decide)

def reverse (g : A) (j : Fin 24) : A := ⟨(g.val+24-j.val)%25,Nat.mod_lt _ (by decide)⟩
def bank (g : A) : Bank round g 89 where
  depth := 23
  idx := ⟨reverse g,by
    intro i j h
    apply Fin.ext
    have e := congrArg Fin.val h
    change (g.val+24-i.val)%25 = (g.val+24-j.val)%25 at e
    have := i.isLt; have := j.isLt; omega⟩
  exclude := by
    intro i e
    have h := congrArg Fin.val e
    change (g.val+24-i.val)%25 = g.val at h
    have := i.isLt; have := g.isLt; omega
  next := by
    intro i
    apply Fin.ext
    change ((g.val+24-(i.val+1))%25+1)%25 = (g.val+24-i.val)%25
    have := g.isLt; have := i.isLt; omega
  head_next := by
    apply Fin.ext
    change ((g.val+24)%25+1)%25 = g.val
    have := g.isLt; omega
  ct := by
    change M g + M (reverse g 0) ≤ 89
    have := (bound_M g).2; have := (bound_M (reverse g 0)).2; omega

end RectangularH3.Centered.Tight
