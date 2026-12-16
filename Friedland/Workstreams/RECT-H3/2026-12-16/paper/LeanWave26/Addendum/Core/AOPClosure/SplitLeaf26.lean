import SplitRaw26
import KernelBool
import NineSplitRoute25

namespace RectangularH3.Split26
open SplitRoute25

private abbrev P := Par (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0)
private abbrev W := Row (Fin 2) (Fin 2) (Fin 3)
private abbrev Q := Col (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0)

/-- The coordinate factors of the one nontrivial base case. -/
private def leafParams : P → ℤ
  | .inl (.inl t,_) => Fin.elim0 t
  | .inl (.inr (.inl t),i) => atBit (([2,3,1] : List Nat).getD t 0) i
  | .inl (.inr (.inr t),_) => Fin.elim0 t
  | .inr (.inl (.inl t,_)) => Fin.elim0 t
  | .inr (.inl (.inr (.inl t),j)) => atBit (([1,2,3] : List Nat).getD t 0) j
  | .inr (.inl (.inr (.inr t),_)) => Fin.elim0 t
  | .inr (.inr (.inl t,_)) => Fin.elim0 t
  | .inr (.inr (.inr (.inl t),k)) => atBit (([7,2,4] : List Nat).getD t 0) k
  | .inr (.inr (.inr (.inr t),k)) => atBit (([3,6,1] : List Nat).getD t 0) k

private def rowIndex (w : W) : Nat := 6*w.1.val + 3*w.2.1.val + w.2.2.val
private def colIndex : Q → Nat
  | .inl (t,_) => Fin.elim0 t
  | .inr (.inl (t,i)) => 2*t.val + i.val
  | .inr (.inr (.inl (t,j))) => 6 + 2*t.val + j.val
  | .inr (.inr (.inr (t,_))) => Fin.elim0 t

private def leafInverse : Matrix Q W ℤ := fun q w => inverse (colIndex q) (rowIndex w)

private def rows : List W :=
  (List.finRange 2).flatMap fun i => (List.finRange 2).flatMap fun j =>
    (List.finRange 3).map fun k => (i,j,k)

private theorem mem_rows (w : W) : w ∈ rows := by
  obtain ⟨i,j,k⟩ := w
  simp [rows]

/-- Rechecks the 144 small integer equalities on the genuine augmented
tangent coefficient matrix, avoiding a cast of the abstract route test. -/
private theorem leafCheck : rows.all (fun i => rows.all (fun j =>
    decide ((matrix leafParams * leafInverse) i j = (1 : Matrix W W ℤ) i j))) = true := by
  kernel_bool_refl

private theorem leafMulAt (i j : W) :
    (matrix leafParams * leafInverse) i j = (1 : Matrix W W ℤ) i j :=
  of_decide_eq_true <| List.all_eq_true.mp
    (List.all_eq_true.mp leafCheck i (mem_rows i)) j (mem_rows j)

private theorem castMatrix {I J K R A B C : Type*}
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (p : Par I J K R A B C → ℤ) :
    (matrix p).map (Int.castRingHom ℂ) = matrix (Int.castRingHom ℂ ∘ p) := by
  ext r c
  rcases r with ⟨i,j,k⟩
  rcases c with ⟨t,u|d|w⟩|⟨t,u⟩|⟨t,d⟩|⟨t,w⟩ <;>
    simp only [Matrix.map_apply, matrix, x, y, z, Function.comp_apply] <;> split <;> simp

theorem small_realized : Realized (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0) := by
  refine ⟨Int.castRingHom ℂ ∘ leafParams, ?_⟩
  have h : matrix leafParams * leafInverse = (1 : Matrix W W ℤ) := funext fun i =>
    funext fun j => leafMulAt i j
  have he := congrArg (fun M : Matrix W W ℤ => M.map (Int.castRingHom ℂ)) h
  rw [Matrix.map_mul, castMatrix, Matrix.map_one _ (map_zero _) (map_one _)] at he
  intro out
  refine ⟨(leafInverse.map (Int.castRingHom ℂ)).mulVec out, ?_⟩
  rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]

#print axioms small_realized
end RectangularH3.Split26
