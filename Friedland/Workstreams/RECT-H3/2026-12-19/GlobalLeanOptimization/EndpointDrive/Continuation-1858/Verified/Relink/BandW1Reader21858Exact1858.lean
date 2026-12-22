import BandW1Reader21858Part0
import BandW1Reader21858Part8
import BandW1Reader21858Part16
import BandW1Reader21858Part24
import BandW1Reader21858Part32

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators


theorem BandW1Reader21858Packed (i : Fin 35) :
    (∑ t : Fin 11, BandW1Reader21858A i t * BandW1Reader21858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW1Reader21858R i)) + 1009 * pack 67108864 (List.ofFn (BandW1Reader21858Q i)) := by
  by_cases h : i.val < 8
  · let q : Fin 8 := ⟨i.val-0,by omega⟩
    have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
      apply Fin.ext
      dsimp [q]
      omega
    rw [← hq]
    exact BandW1Reader21858Part0Eq q
  · by_cases h : i.val < 16
    · let q : Fin 8 := ⟨i.val-8,by omega⟩
      have hq : (⟨8+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact BandW1Reader21858Part8Eq q
    · by_cases h : i.val < 24
      · let q : Fin 8 := ⟨i.val-16,by omega⟩
        have hq : (⟨16+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
          apply Fin.ext
          dsimp [q]
          omega
        rw [← hq]
        exact BandW1Reader21858Part16Eq q
      · by_cases h : i.val < 32
        · let q : Fin 8 := ⟨i.val-24,by omega⟩
          have hq : (⟨24+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
            apply Fin.ext
            dsimp [q]
            omega
          rw [← hq]
          exact BandW1Reader21858Part24Eq q
        · let q : Fin 3 := ⟨i.val-32,by omega⟩
          have hq : (⟨32+q.val,by have := q.isLt; omega⟩ : Fin 35) = i := by
            apply Fin.ext
            dsimp [q]
            omega
          rw [← hq]
          exact BandW1Reader21858Part32Eq q

theorem BandW1Reader21858Exact (i : Fin 35) (j : Fin 9) :
    (∑ t : Fin 11, (BandW1Reader21858A i t : ZMod 1009) * (BandW1Reader21858B t j : ZMod 1009)) = (BandW1Reader21858R i j : ZMod 1009) :=
  zmod_matmul_of_exact_packed_rows1312 (B:=67108864) (p:=1009) (by decide)
    BandW1Reader21858A BandW1Reader21858B BandW1Reader21858R BandW1Reader21858Q (fun t => BandW1Reader21858BWords[t.val]!) BandW1Reader21858BWordRead
    (by
      intro i j
      calc
        _ ≤ ∑ _t : Fin 11, 1008 * 1008 := by
          apply Finset.sum_le_sum
          intro t _
          exact Nat.mul_le_mul
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
        _ < 67108864 := by decide +kernel)
    (fun i j => Nat.mod_lt _ (by decide))
    (by
      intro i j
      have hq : BandW1Reader21858Q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr : BandW1Reader21858R i j < 1009 := Nat.mod_lt _ (by decide)
      omega)
    BandW1Reader21858Packed i j

#print axioms BandW1Reader21858Exact
end RectangularH3.LowDeficit.BAND
