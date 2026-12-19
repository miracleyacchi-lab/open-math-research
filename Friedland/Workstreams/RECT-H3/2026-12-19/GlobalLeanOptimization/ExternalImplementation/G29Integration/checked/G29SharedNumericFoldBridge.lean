import G29Block01SharedNumericList
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.External.G29
open scoped BigOperators

private theorem zipWith_ofFn_g29 {A B C : Type*} {n : Nat} (f : A → B → C)
    (x : Fin n → A) (y : Fin n → B) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

theorem fastBilinear01_ofFn {m n : Nat}
    (x : Fin m → Nat) (y : Fin n → Nat) (q : Fin m → Fin n → Nat) :
    fastBilinear01 (List.ofFn x) (List.ofFn y) (List.ofFn fun i => List.ofFn (q i)) =
      ∑ i : Fin m, ∑ j : Fin n, x i * (y j * q i j) := by
  unfold fastBilinear01
  simp only [zipWith_ofFn_g29, List.sum_ofFn, Finset.mul_sum]
#print axioms fastBilinear01_ofFn
end RectangularH3.External.G29
