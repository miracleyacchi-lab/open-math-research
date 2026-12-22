import Band91Window0Norm0To71818
import Band91Window0Norm8To151818
import Band91Window0Norm16To231818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

theorem window0_allNormRelations1818 (i : Fin 24) :
    (∑ k : Fin 24, uWindow01818 i k * win0CWords1818[k.val]!) =
      pack betaWindow01818 (List.ofFn (rWindow01818 i)) +
      1009 * pack betaWindow01818 (List.ofFn (qWindow01818 i)) := by
  by_cases h0 : i.val < 8
  · let u : Fin 8 := ⟨i.val,h0⟩
    have hi : (⟨0+u.val,by have := u.isLt; omega⟩ : Fin 24) = i := Fin.ext (Nat.zero_add i.val)
    rw [← hi]
    exact window0_norm0To7_1818 u
  · by_cases h1 : i.val < 16
    · let u : Fin 8 := ⟨i.val-8,by omega⟩
      have hi : (⟨8+u.val,by have := u.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hi]
      exact window0_norm8To15_1818 u
    · have h24 := i.isLt
      let u : Fin 8 := ⟨i.val-16,by omega⟩
      have hi : (⟨16+u.val,by have := u.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [u]
        omega
      rw [← hi]
      exact window0_norm16To23_1818 u

theorem window0_normalized_exact1818 (i : Fin 24) (v : Fin 33) :
    (∑ k : Fin 24, (uWindow01818 i k : ZMod 1009) * win0CLiteral1818 k v) =
      (rWindow01818 i v : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=betaWindow01818) (p:=1009) (by decide)
      uWindow01818 allWin0CResidue1818 rWindow01818 qWindow01818 (fun i => win0CWords1818[i.val]!)
      window0_literal_C_words1818
      (by
        intro i j
        calc
          _ ≤ ∑ _k : Fin 24, 1008 * 1008 := by
            apply Finset.sum_le_sum
            intro k _
            exact Nat.mul_le_mul
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          _ < betaWindow01818 := by decide +kernel)
      (fun i j => Nat.mod_lt _ (by decide))
      (by
        intro i j
        have hq : qWindow01818 i j < 65536 := Nat.mod_lt _ (by decide)
        have hr : rWindow01818 i j < 1009 := Nat.mod_lt _ (by decide)
        change _ < 67108864
        omega)
      window0_allNormRelations1818 i v

#print axioms window0_normalized_exact1818
end RectangularH3.LowDeficit.BAND
