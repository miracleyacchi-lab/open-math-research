import UnitUpperD8Marks1828

namespace RectangularH3.D8Coordinate

/-- Route every panel through the same immutable named witness for this row interval. -/
def canonicalRowSplice1854 {n count : Nat} {J K : Type*}
    (start : Nat) (piece : Fin count → J → K)
    (rest : (Fin n × Fin 8) → J → K) (i : Fin n × Fin 8) : J → K :=
  if h : start ≤ key8Marks1828 i ∧ key8Marks1828 i < start+count
  then piece ⟨key8Marks1828 i-start, by omega⟩ else rest i

theorem canonicalRowSplice_at1854 {n count : Nat} {J K : Type*}
    (start : Nat) (piece : Fin count → J → K)
    (rest : (Fin n × Fin 8) → J → K) (i : Fin n × Fin 8) (r : Fin count)
    (hr : key8Marks1828 i = start+r.val) :
    canonicalRowSplice1854 start piece rest i = piece r := by
  unfold canonicalRowSplice1854
  have h : start ≤ key8Marks1828 i ∧ key8Marks1828 i < start+count := by
    have := r.isLt
    omega
  rw [dif_pos h]
  congr 1
  apply Fin.ext
  change key8Marks1828 i-start = r.val
  omega

theorem canonicalRowSplice_prior1854 {n count : Nat} {J K : Type*}
    (start : Nat) (piece : Fin count → J → K)
    (rest : (Fin n × Fin 8) → J → K) (i : Fin n × Fin 8)
    (hi : key8Marks1828 i < start) :
    canonicalRowSplice1854 start piece rest i = rest i := by
  unfold canonicalRowSplice1854
  rw [dif_neg (by omega)]

#print axioms canonicalRowSplice_at1854
#print axioms canonicalRowSplice_prior1854
end RectangularH3.D8Coordinate
