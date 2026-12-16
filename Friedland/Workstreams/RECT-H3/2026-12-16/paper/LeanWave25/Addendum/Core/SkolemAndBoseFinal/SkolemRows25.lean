import Mathlib.Algebra.Group.Fin.Basic

/-! The half-idempotent rows in the Skolem construction. The permutation of
a residue modulo 2n sends even residues to the low half, odd to the high
half. The inverse is explicit; there is no Latin-square existence premise. -/
namespace RectangularH3.ShortPencil.Steiner.Skolem

variable {n : ℕ}
abbrev Color (n : ℕ) := Fin (2*n)

def Low (x : Color n) : Prop := x.val < n
instance (x : Color n) : Decidable (Low x) := by unfold Low; infer_instance

def mate (x : Color n) : Color n :=
  ⟨if x.val < n then x.val+n else x.val-n, by split <;> omega⟩

@[simp] theorem mate_mate (x : Color n) : mate (mate x)=x := by
  apply Fin.ext
  simp only [mate]
  split_ifs <;> omega

@[simp] theorem low_mate (x : Color n) : Low (mate x) ↔ ¬Low x := by
  simp only [Low, mate]
  split <;> omega

def half (z : Color n) : Color n :=
  ⟨if z.val % 2 = 0 then z.val / 2 else z.val / 2 + n, by split <;> omega⟩

def unhalf (x : Color n) : Color n :=
  ⟨if x.val < n then 2*x.val else 2*(x.val-n)+1, by split <;> omega⟩

@[simp] theorem unhalf_half (z : Color n) : unhalf (half z)=z := by
  apply Fin.ext
  simp only [unhalf, half]
  split_ifs <;> omega

@[simp] theorem half_unhalf (x : Color n) : half (unhalf x)=x := by
  apply Fin.ext
  simp only [unhalf, half]
  split_ifs <;> omega

def row (x y : Color n) : Color n := half (x+y)
def solve (x z : Color n) : Color n := unhalf z-x

theorem row_diag (x : Color n) : row x x = if Low x then x else mate x := by
  apply Fin.ext
  simp only [row, half, mate, Low, Fin.val_add_eq_ite]
  split_ifs <;> (try simp only) <;> omega

theorem row_comm (x y : Color n) : row x y=row y x := by
  unfold row
  rw [add_comm]

variable [NeZero n]
@[simp] theorem row_solve (x z : Color n) : row x (solve x z)=z := by
  unfold row solve
  rw [add_sub_cancel,half_unhalf]

@[simp] theorem solve_row (x y : Color n) : solve x (row x y)=y := by
  unfold row solve
  rw [unhalf_half,add_sub_cancel_left]

theorem row_inj (x : Color n) : Function.Injective (row x) := by
  intro y z h
  simpa only [solve_row] using congrArg (solve x) h

#print axioms row_diag
#print axioms row_solve
#print axioms solve_row
end RectangularH3.ShortPencil.Steiner.Skolem
