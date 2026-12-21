import Init

namespace RectangularH3.Krylov.Observer552Candidate

def shiftedPackedDot : Nat → Nat → Nat → Nat → Nat
  | 0, a, _, _ => a
  | k+1, a, o, x =>
      shiftedPackedDot k (a + (o % 1024) * (x % 2^1024))
        (o >>> 10) (x >>> 1056)

theorem shiftedPackedDot_eq_range (k a o x : Nat) :
    shiftedPackedDot k a o x =
      (List.range k).foldl
        (fun acc j => acc + ((o >>> (10*j)) % 1024) * ((x >>> (1056*j)) % 2^1024))
        a := by
  induction k generalizing a o x with
  | zero => rfl
  | succ k ih =>
    rw [shiftedPackedDot, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.mul_zero, Nat.shiftRight_zero]
    congr 1
    funext acc j
    simp only [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]

#print axioms shiftedPackedDot_eq_range
end RectangularH3.Krylov.Observer552Candidate
