import ThirdPurePlanOfGroupedNext
import EarlyCanonicalPurePhysical101
import EarlyPureNumericGrid102
import Plateau

namespace RectangularH3.EarlyTransport46.BelowThree15
open scoped BigOperators

private def U (i : Fin 15) : ℕ := if i.val=4 ∨ i.val=8 ∨ i.val=12 then 1 else 0
private def M (p : Fin 3) (i : Fin 15) : ℕ := p.val+8+U i
private def d (i : Fin 15) : Fin 2 :=
  if i.val=3 ∨ i.val=4 ∨ i.val=7 ∨ i.val=8 ∨ i.val=11 ∨ i.val=12 then 1 else 0
private def primary (i : Fin 15) : Fin 15 := ⟨(i.val+3)%15, Nat.mod_lt _ (by decide)⟩
private def special (i : Fin 15) : Fin 15 := if i.val≤4 then 1 else if i.val≤8 then 2 else 3
private def A (p : Fin 3) (i g : Fin 15) : ℕ :=
  (if primary i=g then (if d i=1 then p.val+5 else p.val+8) else 0) +
  (if special i=g ∧ d i=1 then 3+U i else 0)
private def Q (p : Fin 3) (j : Fin 2) (g : Fin 15) : ℕ :=
  ∑ i : {i : Fin 15 // d i=j}, A p i.val g
private def w (j : Fin 2) : ℕ := j.val
private def T (p : Fin 3) (g : Fin 15) : ℕ := 2*(p.val+8)+14-(M p g+M p ((finRotate 15).symm g))
private theorem hrow : ∀ p i, (∑ g : Fin 15,A p i g)=M p i := by decide +kernel
private theorem hsize : ∀ p i g, A p i g=0 ∨ w (d i)+1≤A p i g := by decide +kernel
private theorem hlegal : ∀ p i g, 0<A p i g → i≠g ∧ finRotate 15 i≠g := by decide +kernel
private theorem hR : ∀ p, (∑ i,M p i)=15*(p.val+8)+3 := by decide +kernel
private theorem hb : ∀ p g,M p g≤2*(p.val+8) := by decide +kernel
private theorem hct : ∀ p g,M p g+M p ((finRotate 15).symm g)<2*(p.val+8)+14 := by decide +kernel
private theorem hfull : ∀ p g,2*(p.val+8)≤M p g+M p ((finRotate 15).symm g) := by decide +kernel
private theorem hclass : ∀ p i,2*(p.val+8)-M p (finRotate 15 i)+w (d i)=M p i := by decide +kernel
private theorem hwidth : ∀ p g j,2*w j+1≤T p g := by decide +kernel
private theorem hslot : ∀ p g,(∑ j,(w j+1)*((Q p j g+T p g-1)/T p g))≤2*(p.val+8)-M p g := by decide +kernel
private theorem hbudget : ∀ p g,(((2*(p.val+8)-M p g)*T p g : ℕ):ℤ) -
    ((15*(p.val+8)+3-M p g-M p ((finRotate 15).symm g) : ℕ):ℤ)≤∑ j,(w j*Q p j g : ℕ) := by decide +kernel

theorem grid_below_three15_fin2333 (p : Fin 3) : GridSpan 15 (2*(p.val+8)) (2*(p.val+8)+14) (15*(p.val+8)+3) := by
  let plan := purePlans98_of_grouped_next d (A p) (M p) (Q p) w
    (fun i g => i≠g ∧ finRotate 15 i≠g) (hrow p) (fun _ _=>rfl) (hsize p) (hlegal p)
  apply grid_of_canonical_pure_physical_plan101 (by decide : 3≤15)
    (M p) (roster_of_count102 (M p) (hR p)) d (Q p) w plan (hb p) (hct p) (hfull p) (hclass p) (hwidth p) (hslot p)
  intro g
  rw [hR]
  exact hbudget p g

theorem grid_below_three15_2333 {m : ℕ} (hl : 8≤m) (hu : m≤10) :
    GridSpan 15 (2*m) (2*m+14) (15*m+3) := by
  let p : Fin 3 := ⟨m-8,by omega⟩
  have hp : p.val+8=m := by dsimp [p]; omega
  simpa only [hp] using grid_below_three15_fin2333 p

theorem below_three15_expected2333 (p : Fin 3) :
    expected 15 (2*(p.val+8)) (2*(p.val+8)+14)=15*(p.val+8)+3 := by
  have h : ∀ p : Fin 3, expected 15 (2*(p.val+8)) (2*(p.val+8)+14)=15*(p.val+8)+3 := by decide +kernel
  exact h p
#print axioms grid_below_three15_2333
#print axioms below_three15_expected2333
end RectangularH3.EarlyTransport46.BelowThree15
