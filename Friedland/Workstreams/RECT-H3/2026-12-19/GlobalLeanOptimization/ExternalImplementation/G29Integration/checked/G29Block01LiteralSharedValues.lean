import G29SharedNumericFoldBridge
import G29Block01SharedListMatch

namespace RectangularH3.External.G29
open scoped BigOperators
set_option maxRecDepth 11000
set_option maxHeartbeats 3500000

private theorem ofFn_getBang_g29 {A : Type*} [Inhabited A] {n : Nat}
    (l : List A) (h : l.length = n) : List.ofFn (fun i : Fin n => l[i.val]!) = l := by
  subst n
  calc
    _ = List.ofFn (fun i : Fin l.length => l[i.val]'i.isLt) := by
      congr 1
      funext i
      exact getElem!_pos l i.val i.isLt
    _ = _ := List.ofFn_getElem

def literalSharedQ01 (k : Fin 2) (i : Fin 24) (j : Fin 46) : F01 :=
  (((sharedEvalQ01 k)[i.val]!)[j.val]! : Nat)

theorem literalSharedQ01_last (k : Fin 2) : literalSharedQ01 k 23 45 = 1 := by
  fin_cases k <;> decide +kernel

private theorem shared_entry_bool01 (k : Fin 2) (b : Bool) (p : Fin 24) (q : Fin 46) :
    reducedMod01 (k,p,q) (if b then 608 else 607) =
      shared01_product k (sharedSource01 b) (sharedSource01 (!b)) p q := by
  cases b
  · exact shared01_first_entry k p q
  · exact shared01_second_entry k p q

/-- All four dots use the original literal reduced matrix and the fixed
    two candidate vectors, not separately asserted residue representatives. -/
theorem literalSharedDot01 (k : Fin 2) (b : Bool) :
    (∑ i : Fin 24, ∑ j : Fin 46, reducedMod01 (k,i,j) (if b then 608 else 607) *
      literalSharedQ01 k i j) =
    (fastBilinear01 (sharedEvalX01 k b) (sharedEvalY01 k b) (sharedEvalQ01 k) : F01) := by
  let x (i : Fin 24) := (sharedEvalX01 k b)[i.val]!
  let y (j : Fin 46) := (sharedEvalY01 k b)[j.val]!
  let q (i : Fin 24) (j : Fin 46) := ((sharedEvalQ01 k)[i.val]!)[j.val]!
  have hx : List.ofFn x = sharedEvalX01 k b :=
    ofFn_getBang_g29 _ (sharedEvalX01_size k b)
  have hy : List.ofFn y = sharedEvalY01 k b :=
    ofFn_getBang_g29 _ (sharedEvalY01_size k b)
  have hq : List.ofFn (fun i => List.ofFn (q i)) = sharedEvalQ01 k := by
    calc
      _ = List.ofFn (fun i : Fin 24 => (sharedEvalQ01 k)[i.val]!) := by
        congr 1
        funext i
        exact ofFn_getBang_g29 _ (sharedEvalQ01_row_size k i)
      _ = _ := ofFn_getBang_g29 _ (sharedEvalQ01_size k)
  have h := fastBilinear01_ofFn x y q
  rw [hx, hy, hq] at h
  rw [h]
  simp only [shared_entry_bool01,sharedProd01_fast_eq,sharedEvalX01_match,sharedEvalY01_match,
    literalSharedQ01, Nat.cast_sum, Nat.cast_mul, x, y, q, mul_assoc]

theorem literalSharedDot01_values (k : Fin 2) (b : Bool) :
    (∑ i : Fin 24, ∑ j : Fin 46, reducedMod01 (k,i,j) (if b then 608 else 607) *
      literalSharedQ01 k i j) =
      (if k.val = 0 then (if b then 188 else 407) else (if b then 9 else 603) : F01) := by
  rw [literalSharedDot01, ← ZMod.natCast_mod]
  fin_cases k <;> cases b
  · exact congrArg (fun a : Nat => (a : F01)) fastBilinear01_0_0
  · exact congrArg (fun a : Nat => (a : F01)) fastBilinear01_0_1
  · exact congrArg (fun a : Nat => (a : F01)) fastBilinear01_1_0
  · exact congrArg (fun a : Nat => (a : F01)) fastBilinear01_1_1

#print axioms literalSharedDot01_values
end RectangularH3.External.G29
