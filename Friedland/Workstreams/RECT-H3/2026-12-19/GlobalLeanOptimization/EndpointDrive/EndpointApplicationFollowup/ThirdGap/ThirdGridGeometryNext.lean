import ThirdGridGeometryGlueNext
import EarlyCanonicalPurePhysical101

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Use the actual geometric endpoint with no rank or chart assumptions. -/
theorem grid_of_grouped_third_next {a b r : ℕ} (ha : 3≤a)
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
    GridSpan a b (a+b+1) r :=
  grid_of_grouped_third_from_literal_next grid_of_canonical_pure_physical_plan101
    ha M hR d A Q row col hsizes hlegal bm ct full hClass hsize hK hX

#print axioms grid_of_grouped_third_next
end RectangularH3.EarlyTransport46
