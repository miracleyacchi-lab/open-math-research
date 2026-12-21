import D8GalePairPack1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
def fastX1422 (t : Fin 437) :=
  (List.ofFn (fun i : Fin 13 => xn t i <<< (40*(i.val*38)))).sum
def fastY1422 (t : Fin 437) :=
  (List.ofFn (fun i : Fin 38 => yn t i <<< (40*i.val))).sum
theorem fastX_read1422 (t : Fin 437) : fastX1422 t = xword t := by
  unfold fastX1422 xword pairBase
  simp only [List.sum_ofFn, Nat.shiftLeft_eq, pow_mul]
theorem fastY_read1422 (t : Fin 437) : fastY1422 t = yword t := by
  unfold fastY1422 yword pairBase
  simp only [List.sum_ofFn, Nat.shiftLeft_eq, pow_mul]
theorem fastPair_read1422 (l : Fin 437 → Nat) :
    (List.ofFn (fun t => l t * (fastX1422 t * fastY1422 t))).sum =
      ∑ t, l t * (xword t * yword t) := by
  simp only [List.sum_ofFn, fastX_read1422, fastY_read1422]
#print axioms fastPair_read1422
end RectangularH3.Case3aD8Gale
