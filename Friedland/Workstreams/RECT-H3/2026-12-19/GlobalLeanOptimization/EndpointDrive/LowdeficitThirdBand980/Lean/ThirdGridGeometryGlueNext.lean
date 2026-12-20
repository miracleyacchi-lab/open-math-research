import ThirdPurePlanOfGroupedNext
import ThirdNumericAllocationPilotNext
import Target

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- The exact signature of the historical geometry is temporarily an explicit dependency. The production wrapper supplies the named existing theorem; there is no new geometry assumption in that wrapper. -/
theorem grid_of_grouped_third_from_literal_next
    (geometry : ∀ {a b c r : ℕ} {J : Type} [Fintype J]
    (_ha : 3 ≤ a) (M : Fin a → ℕ) (_roster : (Σ g, Fin (M g)) ≃ Fin r)
    (d : Fin a → J) (Q : J → Fin a → ℕ) (w : J → ℕ)
    (_plan : PurePlans98 d M Q w (fun i g => i ≠ g ∧ finRotate a i ≠ g))
    (_bm : ∀ g, M g ≤ b)
    (_ct : ∀ g, M g + M ((finRotate a).symm g) < c)
    (_full : ∀ g, b ≤ M g + M ((finRotate a).symm g))
    (_hClass : ∀ i, b-M (finRotate a i)+w (d i)=M i)
    (_hsize : ∀ g j, 2*w j+1 ≤ c-(M g+M ((finRotate a).symm g)))
    (_hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g))))) ≤ b-M g)
    (_hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
      (((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) : ℤ) ≤
        ∑ j, (w j*Q j g : ℕ))
    , GridSpan a b c r) {a b r : ℕ} (ha : 3≤a)
    (M : Fin a → ℕ) (hR : ∑ i, M i = r) (d : Fin a → Fin 3)
    (A : Fin a → Fin a → ℕ) (Q : Fin 3 → Fin a → ℕ)
    (row : ∀ i, (∑ g, A i g)=M i)
    (col : ∀ j g, (∑ i : {i : Fin a // d i=j}, A i.val g)=Q j g)
    (hsizes : ∀ i g, A i g=0 ∨ (d i).val+1≤A i g)
    (hlegal : ∀ i g, 0<A i g → i ≠ g ∧ finRotate a i ≠ g)
    (bm : ∀ g, M g ≤ b)
    (ct : ∀ g, M g + M ((finRotate a).symm g) < a+b+1)
    (full : ∀ g, b ≤ M g + M ((finRotate a).symm g))
    (hClass : ∀ i, b-M (finRotate a i)+(d i).val=M i)
    (hsize : ∀ g (j : Fin 3), 2*j.val+1 ≤ (a+b+1)-(M g+M ((finRotate a).symm g)))
    (hK : ∀ g, (∑ j : Fin 3, (j.val+1)*
      ((Q j g+((a+b+1)-(M g+M ((finRotate a).symm g)))-1)/((a+b+1)-(M g+M ((finRotate a).symm g))))) ≤ b-M g)
    (hX : ∀ g, (((b-M g)*((a+b+1)-(M g+M ((finRotate a).symm g)))) : ℕ) + M g + M ((finRotate a).symm g) ≤
      r + ∑ j : Fin 3, j.val*Q j g) :
    GridSpan a b (a+b+1) r := by
  let roster : (Σ i, Fin (M i)) ≃ Fin r := finFromGroupedCounts M r hR
  let plan := purePlans98_of_grouped_next d A M Q Fin.val
    (fun i g => i ≠ g ∧ finRotate a i ≠ g) row col hsizes hlegal
  apply geometry (J:=Fin 3) ha M roster d Q Fin.val
    plan bm ct full hClass hsize hK
  intro g
  rw [hR]
  have hcast := Int.ofNat_le.mpr (hX g)
  -- Match both casts of the whole delivery sum; do not split it on one side.
  simp only [Nat.cast_add] at hcast
  omega

#print axioms grid_of_grouped_third_from_literal_next

end RectangularH3.EarlyTransport46
