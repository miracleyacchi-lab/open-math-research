import OddT4NotCyclic0338
import PureCanonicalActive2253
import ThirdPurePlanOfGroupedNext
import OuterShiftBudget2033

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat
open RectangularH3.Backwards107

private def U (i : Fin 7) : ℕ := (#[0,4,3,0,5,2,3] : Array ℕ)[i.val]!
private def M (m : ℕ) (i : Fin 7) : ℕ := m-1+U i
private def d (i : Fin 7) : Fin 5 := (#[1,4,0,2,4,2,0] : Array (Fin 5))[i.val]!
private def A (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=4 then m-1
  else if i=1 ∧ g=0 then m+3
  else if i=2 ∧ g=5 then m+2
  else if i=3 ∧ g=6 then m-7
  else if i=3 ∧ g=1 then 6
  else if i=4 ∧ g=3 then m+4
  else if i=5 ∧ g=4 then 3
  else if i=5 ∧ g=1 then m-2
  else if i=6 ∧ g=2 then m+2
  else 0

private def Q (m : ℕ) (j : Fin 5) (g : Fin 7) : ℕ :=
  ∑ i : Fin 7, if d i=j then A m i g else 0

private theorem col (m : ℕ) (j : Fin 5) (g : Fin 7) :
    (∑ i : {i : Fin 7 // d i=j}, A m i.val g)=Q m j g := by
  classical
  rw [←Finset.subtype_univ (fun i : Fin 7 => d i=j),
    Finset.sum_subtype_eq_sum_filter (A m · g),Finset.sum_filter]
  rfl

private def budget (m : ℕ) : Prop :=
  (∑ i,M m i)=7*m+10 ∧
  (∀ i,(∑ g,A m i g)=M m i) ∧
  (∀ i g,A m i g=0 ∨ (d i).val+1≤A m i g) ∧
  (∀ i g,0<A m i g → i≠g ∧ finRotate 7 i≠g) ∧
  (∀ g,M m g≤2*m+1) ∧
  (∀ g,M m g+M m ((finRotate 7).symm g)<2*m+10) ∧
  (∀ g,2*m+1≤M m g+M m ((finRotate 7).symm g)) ∧
  (∀ i,2*m+1-M m (finRotate 7 i)+(d i).val=M m i) ∧
  (∀ g j,0<Q m j g → 2*j.val+1≤2*m+10-(M m g+M m ((finRotate 7).symm g))) ∧
  (∀ g,let t:=2*m+10-(M m g+M m ((finRotate 7).symm g))
    (∑ j : Fin 5,(j.val+1)*((Q m j g+t-1)/t))≤2*m+1-M m g) ∧
  (∀ g,let t:=2*m+10-(M m g+M m ((finRotate 7).symm g))
    ((((2*m+1-M m g)*t : ℕ):ℤ)-((7*m+10-M m g-M m ((finRotate 7).symm g):ℕ):ℤ))≤
      ∑ j : Fin 5,(j.val*Q m j g : ℕ))

private theorem certs (x : Fin 6) : budget (27+x.val) := by
  unfold budget
  revert x
  decide +kernel

/-- One shared affine grouped allocation across the next interval.
The width-two donor 3 is split (6,m−7) and donor 5 is split (3,m−2).
Width-two shares are charged once in the target's combined Q. -/
theorem grid_odd_t4_a7l10_grouped0338 {m : ℕ} (hm : 27≤m) (hu : m≤32) :
    GridSpan 7 (2*m+1) (2*m+10) (expected 7 (2*m+1) (2*m+10)) := by
  rw [odd_t4_a7_rank_ten0338 (by omega) (by omega)]
  let x : Fin 6 := ⟨m-27,by omega⟩
  have he : 27+x.val=m := by dsimp [x]; omega
  have hb := certs x
  rw [he] at hb
  obtain ⟨hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hK,hX⟩ := hb
  let p := purePlans98_of_grouped_next d (A m) (M m) (Q m) Fin.val
    (fun i g => i≠g ∧ finRotate 7 i≠g) hrow (col m) hsizes hlegal
  apply grid_of_canonical_pure_physical_plan_active2253 (by decide) (M m)
    (roster_of_count102 (M m) hr) d (Q m) Fin.val p hM hct hfull hclass hsize hK
  intro g
  rw [hr]
  exact hX g

#print axioms grid_odd_t4_a7l10_grouped0338
end RectangularH3.EarlyTransport46
