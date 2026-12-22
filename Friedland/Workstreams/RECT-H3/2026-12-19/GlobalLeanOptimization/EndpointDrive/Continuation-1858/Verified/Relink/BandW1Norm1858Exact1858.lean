import BandW1Norm1858Part0
import BandW1Norm1858Part8
import BandW1Norm1858Part16

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators


theorem BandW1Norm1858Packed (i : Fin 24) :
    (∑ t : Fin 24, BandW1Norm1858A i t * BandW1Norm1858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW1Norm1858R i)) + 1009 * pack 67108864 (List.ofFn (BandW1Norm1858Q i)) := by
  by_cases h : i.val < 8
  · let q : Fin 8 := ⟨i.val-0,by omega⟩
    have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
      apply Fin.ext
      dsimp [q]
      omega
    rw [← hq]
    exact BandW1Norm1858Part0Eq q
  · by_cases h : i.val < 16
    · let q : Fin 8 := ⟨i.val-8,by omega⟩
      have hq : (⟨8+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact BandW1Norm1858Part8Eq q
    · let q : Fin 8 := ⟨i.val-16,by omega⟩
      have hq : (⟨16+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact BandW1Norm1858Part16Eq q

theorem BandW1Norm1858Exact (i : Fin 24) (j : Fin 31) :
    (∑ t : Fin 24, (BandW1Norm1858A i t : ZMod 1009) * (BandW1Norm1858B t j : ZMod 1009)) = (BandW1Norm1858R i j : ZMod 1009) :=
  zmod_matmul_of_exact_packed_rows1312 (B:=67108864) (p:=1009) (by decide)
    BandW1Norm1858A BandW1Norm1858B BandW1Norm1858R BandW1Norm1858Q (fun t => BandW1Norm1858BWords[t.val]!) BandW1Norm1858BWordRead
    (by
      intro i j
      calc
        _ ≤ ∑ _t : Fin 24, 1008 * 1008 := by
          apply Finset.sum_le_sum
          intro t _
          exact Nat.mul_le_mul
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
        _ < 67108864 := by decide +kernel)
    (fun i j => Nat.mod_lt _ (by decide))
    (by
      intro i j
      have hq : BandW1Norm1858Q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr : BandW1Norm1858R i j < 1009 := Nat.mod_lt _ (by decide)
      omega)
    BandW1Norm1858Packed i j

#print axioms BandW1Norm1858Exact
end RectangularH3.LowDeficit.BAND
