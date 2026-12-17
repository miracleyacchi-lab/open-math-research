import SecondEndpoint181Marks143
namespace RectangularH3.Second
def earlyBlockEquiv181 (j : Fin 61) (hj : j.val < 60) :
    Fin 33 ≃ ({k : Fin 181 // owner181 k = j} × Fin 11) where
  toFun v :=
    let k : Fin 181 := ⟨3*j.val+v.val/11, by have := v.isLt; omega⟩
    (⟨k, (owner181_members k j).mpr (by
       have := v.isLt
       change 3 * j.val ≤ 3 * j.val + v.val / 11 ∧
         3 * j.val + v.val / 11 < 3 * j.val + 3
       omega)⟩, ⟨v.val%11, by omega⟩)
  invFun v := ⟨(v.1.val.val-3*j.val)*11+v.2.val, by
    have hk := (owner181_members _ _).mp v.1.property
    have hv := v.2.isLt
    omega⟩
  left_inv := by
    intro v
    apply Fin.ext
    change ((3 * j.val + v.val / 11) - 3 * j.val) * 11 + v.val % 11 = v.val
    omega
  right_inv := by
    intro v
    have hk := (owner181_members _ _).mp v.1.property
    have hv := v.2.isLt
    apply Prod.ext
    · apply Subtype.ext
      apply Fin.ext
      change 3*j.val+((v.1.val.val-3*j.val)*11+v.2.val)/11 = v.1.val.val
      omega
    · apply Fin.ext
      change ((v.1.val.val-3*j.val)*11+v.2.val)%11 = v.2.val
      omega
def lastBlockEquiv181 :
    Fin 11 ≃ ({k : Fin 181 // owner181 k = ⟨60, by decide⟩} × Fin 11) where
  toFun v := (⟨⟨180, by decide⟩, (owner181_last _).mpr rfl⟩, v)
  invFun v := v.2
  left_inv _ := rfl
  right_inv v := Prod.ext
    (Subtype.ext (Fin.ext ((owner181_last _).mp v.1.property).symm))
    rfl
#print axioms earlyBlockEquiv181
#print axioms lastBlockEquiv181
end RectangularH3.Second
