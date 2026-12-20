import G29CommonFactorTiles

namespace RectangularH3.External.G29

/-- One shared proof object covers the literal global coordinates of a
rectangle; neighboring certificates cannot introduce their own factors. -/
def LeadingRectangle (k : Fin 2) (F : PackedLeadingFactors) (r c h w : Nat) : Prop :=
  ∀ i j : Fin 1103, r ≤ i.val → i.val < r+h →
    c ≤ j.val → j.val < c+w → LeadingTileCorrect k F i j

theorem LeadingRectangle.ofFin {k : Fin 2} {F : PackedLeadingFactors}
    {r c h w : Nat} (hr : r+h ≤ 1103) (hc : c+w ≤ 1103)
    (H : ∀ (i : Fin h) (j : Fin w),
      LeadingTileCorrect k F ⟨r+i.val,by omega⟩ ⟨c+j.val,by omega⟩) :
    LeadingRectangle k F r c h w := by
  intro i j hi hi' hj hj'
  let i' : Fin h := ⟨i.val-r,by omega⟩
  let j' : Fin w := ⟨j.val-c,by omega⟩
  have ei : (⟨r+i'.val,by omega⟩ : Fin 1103) = i := by
    apply Fin.ext
    change r+(i.val-r) = i.val
    omega
  have ej : (⟨c+j'.val,by omega⟩ : Fin 1103) = j := by
    apply Fin.ext
    change c+(j.val-c) = j.val
    omega
  exact ei ▸ ej ▸ H i' j'

theorem LeadingRectangle.joinCols {k : Fin 2} {F : PackedLeadingFactors}
    {r c h w₁ w₂ : Nat}
    (L : LeadingRectangle k F r c h w₁)
    (R : LeadingRectangle k F r (c+w₁) h w₂) :
    LeadingRectangle k F r c h (w₁+w₂) := by
  intro i j hi hi' hj hj'
  by_cases h : j.val < c+w₁
  · exact L i j hi hi' hj h
  · exact R i j hi hi' (by omega) (by omega)

theorem LeadingRectangle.joinRows {k : Fin 2} {F : PackedLeadingFactors}
    {r c h₁ h₂ w : Nat}
    (T : LeadingRectangle k F r c h₁ w)
    (B : LeadingRectangle k F (r+h₁) c h₂ w) :
    LeadingRectangle k F r c (h₁+h₂) w := by
  intro i j hi hi' hj hj'
  by_cases h : i.val < r+h₁
  · exact T i j hi h hj hj'
  · exact B i j (by omega) (by omega) hj hj'

theorem LeadingRectangle.full {k : Fin 2} {F : PackedLeadingFactors}
    (h : LeadingRectangle k F 0 0 1103 1103) :
    ∀ i j, LeadingTileCorrect k F i j := fun i j =>
  h i j (Nat.zero_le _) i.isLt (Nat.zero_le _) j.isLt

#print axioms LeadingRectangle.ofFin
#print axioms LeadingRectangle.joinCols
#print axioms LeadingRectangle.joinRows
#print axioms LeadingRectangle.full
end RectangularH3.External.G29
