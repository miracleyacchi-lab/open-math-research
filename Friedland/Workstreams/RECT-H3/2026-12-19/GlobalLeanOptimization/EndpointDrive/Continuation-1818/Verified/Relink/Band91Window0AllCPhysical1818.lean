import Band91Window0CWords1To8_1818
import Band91Window0CWords9To16_1818
import Band91Window0CWords17To23_1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


theorem window0_CWords0_reuse1818 :
    (∑ k : Fin 35, allWin0ACoeff1818 0 k * win0VWord1818 k) =
      pack betaWindow01818 (List.ofFn (allWin0CResidue1818 0)) +
      1009 * pack betaWindow01818 (List.ofFn (allWin0CQuotient1818 0)) := by
  have ha k : allWin0ACoeff1818 0 k = win0Row0A1818 0 k := by
    rw [← window0_allACoeffActual1818 0]
    exact (donor91ArmCached_eq1818 0 k).trans (window0_firstRowA_cache1818 k)
  have hr : allWin0CResidue1818 0 = win0Row0R1818 0 := by
    have h : ∀ j : Fin 33, allWin0CResidue1818 0 j = win0Row0R1818 0 j := by decide +kernel
    exact funext h
  have hq : allWin0CQuotient1818 0 = win0Row0Q1818 0 := by
    have h : ∀ j : Fin 33, allWin0CQuotient1818 0 j = win0Row0Q1818 0 j := by decide +kernel
    exact funext h
  simpa only [ha,hr,hq] using window0_row0_packed_product1818 0

theorem window0_allCPacked1818 (i : Fin 24) :
    (∑ k : Fin 35, allWin0ACoeff1818 i k * win0VWord1818 k) =
      pack betaWindow01818 (List.ofFn (allWin0CResidue1818 i)) +
      1009 * pack betaWindow01818 (List.ofFn (allWin0CQuotient1818 i)) := by
  by_cases h0 : i.val = 0
  · rw [show i=0 from Fin.ext h0]
    exact window0_CWords0_reuse1818
  · by_cases hb1 : i.val < 9
    · let q : Fin 8 := ⟨i.val-1,by omega⟩
      have hq : (⟨1+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact window0_CWords1To8_1818 q
    · by_cases hb9 : i.val < 17
      · let q : Fin 8 := ⟨i.val-9,by omega⟩
        have hq : (⟨9+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
          apply Fin.ext
          dsimp [q]
          omega
        rw [← hq]
        exact window0_CWords9To16_1818 q
      · let q : Fin 7 := ⟨i.val-17,by omega⟩
        have hq : (⟨17+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
          apply Fin.ext
          dsimp [q]
          omega
        rw [← hq]
        exact window0_CWords17To23_1818 q

def win0DonorMatrix1818 : Matrix (Fin 24) (Fin 35) (ZMod 1009) :=
  armPhysical1818 donor91win0

theorem window0_allCPhysical1818 :
    win0DonorMatrix1818 * window0VPhysical1818 = win0CLiteral1818 := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=betaWindow01818) (p:=1009) (by decide)
      allWin0ACoeff1818 window0VNat1818 allWin0CResidue1818 allWin0CQuotient1818
      win0VWord1818 window0_allVWords1818
      (by
        intro i j
        calc
          _ ≤ ∑ _k : Fin 35, 1008 * 1008 := by
            apply Finset.sum_le_sum
            intro k _
            exact Nat.mul_le_mul
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          _ < betaWindow01818 := by decide +kernel)
      (fun i j => Nat.mod_lt _ (by decide))
      (by
        intro i j
        have hq : allWin0CQuotient1818 i j < 65536 := Nat.mod_lt _ (by decide)
        have hr : allWin0CResidue1818 i j < 1009 := Nat.mod_lt _ (by decide)
        change _ < 67108864
        omega)
      window0_allCPacked1818
  have hA (i k) : (allWin0ACoeff1818 i k : ZMod 1009) = win0DonorMatrix1818 i k :=
    (congrArg (fun n : Nat => (n : ZMod 1009)) (congrFun (window0_allACoeffActual1818 i).symm k)).trans
      (armRawNat_cast1818 donor91win0 i k)
  ext i j
  exact (Matrix.mul_apply (M:=win0DonorMatrix1818) (N:=window0VPhysical1818) (i:=i) (k:=j)).trans
    (by simpa only [hA,window0VNat_cast1818,win0CLiteral1818] using e i j)

#print axioms window0_allCPacked1818
#print axioms window0_allCPhysical1818
end RectangularH3.LowDeficit.BAND
