import BandW1Donor1858Part0
import BandW1Donor1858Part4
import BandW1Donor1858Part8
import BandW1Donor1858Part12
import BandW1Donor1858Part16
import BandW1Donor1858Part20
import BandW1Physical1858Data1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


theorem bandW1Donor1858All (i : Fin 24) :
    pack betaArm1818 (List.ofFn (bandW1Donor1858Cached i)) = bandW1Donor1858Word i := by
  by_cases h : i.val < 4
  · let q : Fin 4 := ⟨i.val-0,by omega⟩
    have hq : (⟨0+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
      apply Fin.ext
      dsimp [q]
      omega
    rw [← hq]
    exact bandW1Donor1858Part0 q
  · by_cases h : i.val < 8
    · let q : Fin 4 := ⟨i.val-4,by omega⟩
      have hq : (⟨4+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
        apply Fin.ext
        dsimp [q]
        omega
      rw [← hq]
      exact bandW1Donor1858Part4 q
    · by_cases h : i.val < 12
      · let q : Fin 4 := ⟨i.val-8,by omega⟩
        have hq : (⟨8+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
          apply Fin.ext
          dsimp [q]
          omega
        rw [← hq]
        exact bandW1Donor1858Part8 q
      · by_cases h : i.val < 16
        · let q : Fin 4 := ⟨i.val-12,by omega⟩
          have hq : (⟨12+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
            apply Fin.ext
            dsimp [q]
            omega
          rw [← hq]
          exact bandW1Donor1858Part12 q
        · by_cases h : i.val < 20
          · let q : Fin 4 := ⟨i.val-16,by omega⟩
            have hq : (⟨16+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
              apply Fin.ext
              dsimp [q]
              omega
            rw [← hq]
            exact bandW1Donor1858Part16 q
          · let q : Fin 4 := ⟨i.val-20,by omega⟩
            have hq : (⟨20+q.val,by have := q.isLt; omega⟩ : Fin 24) = i := by
              apply Fin.ext
              dsimp [q]
              omega
            rw [← hq]
            exact bandW1Donor1858Part20 q

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem bandW1Donor1858LiteralWords : ∀ i : Fin 24,
    pack betaArm1818 (List.ofFn (BandW1Physical1858A i)) = bandW1Donor1858Word i := by
  decide +kernel

theorem bandW1Donor1858Physical (i : Fin 24) (j : Fin 35) :
    (BandW1Physical1858A i j : ZMod 1009) = armPhysical1818 bandW1Donor1858Label i j := by
  have hraw : armRawNat1818 bandW1Donor1858Label i = BandW1Physical1858A i :=
    (pack_ofFn_eq_iff (by decide) (armRawNat1818 bandW1Donor1858Label i) (BandW1Physical1858A i)
      (by intro v; exact lt_trans (Nat.mod_lt _ (by decide : 0<1009)) (by decide))
      (by intro v; exact lt_trans (Nat.mod_lt _ (by decide : 0<1009)) (by decide))).mp
      ((congrArg (fun f : Fin 35 → Nat => pack betaArm1818 (List.ofFn f))
        (funext (bandW1Donor1858CachedEq i))).trans
        ((bandW1Donor1858All i).trans (bandW1Donor1858LiteralWords i).symm))
  exact (congrArg (fun q : Nat => (q : ZMod 1009)) (congrFun hraw.symm j)).trans
    (armRawNat_cast1818 bandW1Donor1858Label i j)

#print axioms bandW1Donor1858Physical
end RectangularH3.LowDeficit.BAND
