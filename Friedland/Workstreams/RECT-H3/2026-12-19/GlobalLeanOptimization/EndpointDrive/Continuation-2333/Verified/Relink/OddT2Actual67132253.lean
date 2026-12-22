import ThirdPurePlanOfGroupedNext
import EarlyCanonicalPurePhysical101
import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46.OddT2Actual67132253
open scoped BigOperators

private def M (i : Fin 6) : ℕ := if i=0 then 3 else 4
private def d (i : Fin 6) : Fin 2 := (#[0,1,1,1,1,0] : Array (Fin 2))[i.val]!
private def Rcv (i : Fin 6) : Fin 6 := (#[2,0,0,1,3,4] : Array (Fin 6))[i.val]!
private def A (i g : Fin 6) : ℕ := if Rcv i=g then M i else 0
private def Q (j : Fin 2) (g : Fin 6) : ℕ :=
  if j=0 then (#[0,0,3,0,4,0] : Array ℕ)[g.val]! else
    (#[8,4,0,4,0,0] : Array ℕ)[g.val]!
private def w (j : Fin 2) : ℕ := j.val
private def T (g : Fin 6) : ℕ := 13-(M g+M ((finRotate 6).symm g))

private theorem hrow : ∀ i : Fin 6, (∑ g : Fin 6,A i g)=M i := by decide +kernel
private theorem hcol : ∀ j g, (∑ i : {i : Fin 6 // d i=j}, A i.val g)=Q j g := by decide +kernel
private theorem hsize : ∀ i g, A i g=0 ∨ w (d i)+1≤A i g := by decide +kernel
private theorem hlegal : ∀ i g, 0<A i g → i≠g ∧ finRotate 6 i≠g := by decide +kernel
private theorem hR : (∑ i,M i)=23 := by decide +kernel
private theorem hb : ∀ g,M g≤7 := by decide +kernel
private theorem hct : ∀ g,M g+M ((finRotate 6).symm g)<13 := by decide +kernel
private theorem hfull : ∀ g,7≤M g+M ((finRotate 6).symm g) := by decide +kernel
private theorem hclass : ∀ i,7-M (finRotate 6 i)+w (d i)=M i := by decide +kernel
private theorem hwidth : ∀ g j,2*w j+1≤T g := by decide +kernel
private theorem hslot : ∀ g,(∑ j,(w j+1)*((Q j g+T g-1)/T g))≤7-M g := by decide +kernel
private theorem hbudget : ∀ g,(((7-M g)*T g : ℕ):ℤ) -
    ((23-M g-M ((finRotate 6).symm g) : ℕ):ℤ)≤∑ j,(w j*Q j g : ℕ) := by decide +kernel

theorem grid_6_7_13_2253 : GridSpan 6 7 13 23 := by
  let plan := purePlans98_of_grouped_next d A M Q w
    (fun i g => i≠g ∧ finRotate 6 i≠g) hrow hcol hsize hlegal
  apply grid_of_canonical_pure_physical_plan101 (by decide : 3≤6)
    M (roster_of_count102 M hR) d Q w plan hb hct hfull hclass hwidth hslot
  intro g
  rw [hR]
  exact hbudget g

#print axioms grid_6_7_13_2253
end RectangularH3.EarlyTransport46.OddT2Actual67132253
