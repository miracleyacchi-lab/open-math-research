import TwoTicketNumeric188
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Narrow residue data for the 76 auxiliary certificates. This
checker never trusts an externally computed inverse; it consumes
kernel-evaluated modular products of bounded packed rows. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix RectangularH3.SmallWide.Split188

structure CorePacked200 where
  data : ℕ
  cols : ℕ

def CorePacked200.digit (A : CorePacked200) (i j : ℕ) : ℕ :=
  (A.data >>> (10*(A.cols*i+j))) % 1024

def CorePacked200.matrix {m n : ℕ} (A : CorePacked200) :
    Matrix (Fin m) (Fin n) (ZMod 1009) :=
  fun i j => A.digit i.val j.val

def corePackedMul200 (k : ℕ) (A B : CorePacked200) (i j : ℕ) : ℕ :=
  dotNat k (fun l => A.digit i l.val * B.digit l.val j) % 1009

theorem core_packed_inverse200 {m : ℕ} (A I : CorePacked200)
    (h : ∀ i j : Fin m, corePackedMul200 m A I i.val j.val = if i=j then 1 else 0) :
    (A.matrix : Matrix (Fin m) (Fin m) (ZMod 1009)) * I.matrix = 1 := by
  ext i j
  have hh := congrArg (fun n : ℕ => (n : ZMod 1009)) (h i j)
  simp only [corePackedMul200,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul] at hh
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases e : i=j <;> simpa [CorePacked200.matrix,e] using hh

theorem core_packed_zero200 {m n k : ℕ} (A B : CorePacked200)
    (h : ∀ (i : Fin m) (j : Fin n), corePackedMul200 k A B i.val j.val = 0) :
    (A.matrix : Matrix (Fin m) (Fin k) (ZMod 1009)) *
      (B.matrix : Matrix (Fin k) (Fin n) (ZMod 1009)) = 0 := by
  ext i j
  have hh := congrArg (fun n : ℕ => (n : ZMod 1009)) (h i j)
  simp only [corePackedMul200,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul] at hh
  exact hh

#print axioms core_packed_inverse200
#print axioms core_packed_zero200
end RectangularH3.FortyEight.SmallWide
