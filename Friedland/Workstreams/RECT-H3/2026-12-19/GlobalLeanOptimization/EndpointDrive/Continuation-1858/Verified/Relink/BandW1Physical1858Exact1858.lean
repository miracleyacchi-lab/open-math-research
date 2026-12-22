import BandW1Physical1858Part0
import BandW1Physical1858Part8
import BandW1Physical1858Part16

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators


theorem BandW1Physical1858Packed (i : Fin 24) :
    (∑ t : Fin 35, BandW1Physical1858A i t * BandW1Physical1858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW1Physical1858R i)) + 1009 * pack 67108864 (List.ofFn (BandW1Physical1858Q i)) := by
  by_cases h : i.val < 8
  · let q : Fin 8 := ⟨i.val-0,by omega⟩
    have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
      apply Fin.ext
      dsimp [q]
      omega
    rw [← hq]
    exact BandW1Physical1858Part0Eq q
  · by_cases h : i.val < 16
    · let q : Fin 8 := ⟨i.val-8,by omega⟩
      have hq : (⟨8+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact BandW1Physical1858Part8Eq q
    · let q : Fin 8 := ⟨i.val-16,by omega⟩
      have hq : (⟨16+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact BandW1Physical1858Part16Eq q

theorem BandW1Physical1858Exact (i : Fin 24) (j : Fin 31) :
    (∑ t : Fin 35, (BandW1Physical1858A i t : ZMod 1009) * (BandW1Physical1858B t j : ZMod 1009)) = (BandW1Physical1858R i j : ZMod 1009) :=
  zmod_matmul_of_exact_packed_rows1312 (B:=67108864) (p:=1009) (by decide)
    BandW1Physical1858A BandW1Physical1858B BandW1Physical1858R BandW1Physical1858Q (fun t => BandW1Physical1858BWords[t.val]!) BandW1Physical1858BWordRead
    (by
      intro i j
      calc
        _ ≤ ∑ _t : Fin 35, 1008 * 1008 := by
          apply Finset.sum_le_sum
          intro t _
          exact Nat.mul_le_mul
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
        _ < 67108864 := by decide +kernel)
    (fun i j => Nat.mod_lt _ (by decide))
    (by
      intro i j
      have hq : BandW1Physical1858Q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr : BandW1Physical1858R i j < 1009 := Nat.mod_lt _ (by decide)
      omega)
    BandW1Physical1858Packed i j

#print axioms BandW1Physical1858Exact
end RectangularH3.LowDeficit.BAND
