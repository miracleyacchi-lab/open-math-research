/-! Verify a predicate on an ordered partition of Fin n. Each leaf uses
the original index. The gluing rules do not assume any row equations. -/
namespace Friedland.FinIntervals

variable {n : Nat} (P : Fin n → Prop)

def holds (s k : Nat) (h : s+k ≤ n) : Prop :=
  ∀ i : Fin k, P ⟨s+i.val, by omega⟩

theorem join (s k m : Nat) (bound : s+(k+m) ≤ n)
    (left : holds P s k (by omega))
    (right : holds P (s+k) m (by omega)) :
    holds P s (k+m) bound := by
  intro i
  by_cases h : i.val < k
  · exact left ⟨i.val,h⟩
  · have ht := right ⟨i.val-k, by omega⟩
    have eq : (⟨s+k+(i.val-k), by omega⟩ : Fin n) = ⟨s+i.val, by omega⟩ :=
      Fin.ext (by simp only; omega)
    exact eq ▸ ht

theorem close (bound : 0+n ≤ n) (h : holds P 0 n bound) : ∀ i, P i := by
  intro i
  have eq : (⟨0+i.val, by omega⟩ : Fin n) = i := Fin.ext (Nat.zero_add i.val)
  exact eq ▸ h i

#print axioms join
#print axioms close
end Friedland.FinIntervals
