import ResearchVerification.Friedland.SquareH2.PackedRectangular1009

/-! Sequential base-1009 dot product for retained packed witnesses.
The theorem is an equality with the existing packed row sum. -/
namespace ResearchVerification.Friedland.SquareH2.PackedRowDigits1009
open scoped BigOperators
open PackedRectangular1009

def dotDigits (b : ℕ) : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n+1, v, u => (v % b)*u 0 + dotDigits b n (v/b) (fun j => u j.succ)

theorem dotDigits_eq (b n v : ℕ) (u : Fin n → ℕ) :
    dotDigits b n v u = ∑ j : Fin n,(v / b^j.val % b)*u j := by
  induction n generalizing v with
  | zero => simp [dotDigits]
  | succ n ih =>
    rw [dotDigits,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,Nat.div_one,Fin.val_succ]
    apply congrArg (fun t : ℕ => (v % b)*u 0+t)
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul,pow_succ']

theorem rowSum_eq {n : ℕ} (rows : Array ℕ) (code : Fin n → ℕ)
    (i : Fin n) :
    rowSum (packedMatrix rows) code i =
      dotDigits 1009 n (rows[i.val]?.getD 0) code := by
  rw [dotDigits_eq]
  unfold rowSum
  apply Finset.sum_congr rfl
  intro j _
  simp only [packedMatrix,ZMod.val_natCast,Nat.mod_mod]

#print axioms dotDigits_eq
#print axioms rowSum_eq
end ResearchVerification.Friedland.SquareH2.PackedRowDigits1009
