import TwoTicketRank187

namespace RectangularH3.SmallWide.Split188
open Matrix

abbrev Q : Type := ZMod 65521
abbrev Digits := Array (Array Nat)
def digit (D : Digits) (i j : Nat) : Nat  := (D[i]!)[j]!
def matrixOf {m n : Nat} (D : Digits) : Matrix (Fin m) (Fin n) Q :=
  fun i j => digit D i.val j.val

def dotNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + dotNat n (fun j => f j.succ)

theorem dotNat_eq_sum (n : Nat) (f : Fin n → Nat) :
    dotNat n f = ∑ i, f i := by
  induction n with
  | zero => simp [dotNat]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih _)

def checkMul (k : Nat) (A B : Digits) (i j : Nat) : Nat :=
  dotNat k (fun l => digit A i l.val * digit B l.val j) % 65521

theorem check_mul_sound {m k n : Nat} (A B C : Digits)
    (h : ∀ i : Fin m, ∀ j : Fin n, checkMul k A B i.val j.val = digit C i.val j.val) :
    (matrixOf A : Matrix (Fin m) (Fin k) Q) * (matrixOf B : Matrix (Fin k) (Fin n) Q) = matrixOf C := by
  ext i j
  have hh := congrArg (fun n : Nat => (n : Q)) (h i j)
  simpa only [checkMul,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul,
    Matrix.mul_apply,matrixOf] using hh

theorem check_inverse_sound {m : Nat} (A B : Digits)
    (h : ∀ i j : Fin m, checkMul m A B i.val j.val = if i = j then 1 else 0) :
    (matrixOf A : Matrix (Fin m) (Fin m) Q) * matrixOf B = 1 := by
  ext i j
  have hh := congrArg (fun n : Nat => (n : Q)) (h i j)
  simp only [checkMul,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul] at hh
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = j <;> simpa [hi,matrixOf] using hh

theorem check_normal_sound {m k : Nat} (P U B : Digits)
    (h : ∀ i : Fin m, ∀ j : Fin k,
      (checkMul m P U i.val j.val + digit B i.val j.val) % 65521 = 0) :
    (matrixOf P : Matrix (Fin m) (Fin m) Q) * (matrixOf U : Matrix (Fin m) (Fin k) Q) = -(matrixOf B) := by
  ext i j
  have hh := congrArg (fun n : Nat => (n : Q)) (h i j)
  simp only [checkMul,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,
    Nat.cast_zero] at hh
  have hq : ((matrixOf P : Matrix (Fin m) (Fin m) Q) * (matrixOf U : Matrix (Fin m) (Fin k) Q)) i j + (matrixOf B : Matrix (Fin m) (Fin k) Q) i j = 0 := by
    simpa only [Matrix.mul_apply, matrixOf] using hh
  change _ = -((matrixOf B : Matrix (Fin m) (Fin k) Q) i j)
  rw [←zero_sub (matrixOf B i j : Q), ←hq, add_sub_cancel_right]

#print axioms check_mul_sound
#print axioms check_inverse_sound
#print axioms check_normal_sound
end RectangularH3.SmallWide.Split188
