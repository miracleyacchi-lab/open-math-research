import FiveCoreSameBpLiteralPart00
import FiveCoreSameBpLiteralPart11
import FiveCoreSameBpLiteralPart22
import FiveCoreSameBpLiteralPart33
import FiveCoreSameBpLiteralPart44
import FiveCoreSameBpLiteralPart55
import FiveCoreSameBpLiteralPart66
import FiveCoreSameBpLiteralPart77

namespace RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
open Matrix
open RectH3.Generated.FiveCore_sameBp

theorem integer_readback (i : Fin 86) (j : Fin 35) :
    physicalPairFinite x y Q selected false false (rows i) (cols j) = cotangentInt i j := by
  by_cases h0 : i.val < 11
  · let q : Fin 11 := ⟨i.val-0,by omega⟩
    have H : (⟨0+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
    rw [← H]
    exact integer_readback_00 q j
  · by_cases h1 : i.val < 22
    · let q : Fin 11 := ⟨i.val-11,by omega⟩
      have H : (⟨11+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
      rw [← H]
      exact integer_readback_11 q j
    · by_cases h2 : i.val < 33
      · let q : Fin 11 := ⟨i.val-22,by omega⟩
        have H : (⟨22+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
        rw [← H]
        exact integer_readback_22 q j
      · by_cases h3 : i.val < 44
        · let q : Fin 11 := ⟨i.val-33,by omega⟩
          have H : (⟨33+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
          rw [← H]
          exact integer_readback_33 q j
        · by_cases h4 : i.val < 55
          · let q : Fin 11 := ⟨i.val-44,by omega⟩
            have H : (⟨44+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
            rw [← H]
            exact integer_readback_44 q j
          · by_cases h5 : i.val < 66
            · let q : Fin 11 := ⟨i.val-55,by omega⟩
              have H : (⟨55+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
              rw [← H]
              exact integer_readback_55 q j
            · by_cases h6 : i.val < 77
              · let q : Fin 11 := ⟨i.val-66,by omega⟩
                have H : (⟨66+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
                rw [← H]
                exact integer_readback_66 q j
              · let q : Fin 9 := ⟨i.val-77,by omega⟩
                have H : (⟨77+q.val, by omega⟩ : Fin 86) = i := Fin.ext (by dsimp [q]; omega)
                rw [← H]
                exact integer_readback_77 q j

theorem actual_original_sameBp_pair_injective :
    Function.Injective (physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected false false).mulVec := by
  let A := physicalPairMatrix
      (fun g ν i => (x g ν i : ℂ)) (fun g ν j => (y g ν j : ℂ))
      (fun g => (Q g).map (Int.castRingHom ℂ)) selected false false
  apply original_injective_of_submatrix A rows cols
  have hi : (physicalPairFinite x y Q selected false false).submatrix rows cols =
      cotangentInt := Matrix.ext integer_readback
  have hm : (physicalPairFinite x y Q selected false false).map (Int.castRingHom ℂ) = A := by
    rw [physicalPairFinite_eq_over,physicalPairOver_map]
    rfl
  have he := congrArg (fun M : Matrix (Fin 86) (Fin 35) ℤ => M.map (Int.castRingHom ℂ)) hi
  change ((physicalPairFinite x y Q selected false false).map
    (Int.castRingHom ℂ)).submatrix rows cols = cotangentInt.map (Int.castRingHom ℂ) at he
  rw [hm] at he
  exact he.symm ▸ cotangentCharZero

#print axioms integer_readback
#print axioms actual_original_sameBp_pair_injective
end RectangularH3.FiveCorePoles.Cotangent.SameBpPhysical
