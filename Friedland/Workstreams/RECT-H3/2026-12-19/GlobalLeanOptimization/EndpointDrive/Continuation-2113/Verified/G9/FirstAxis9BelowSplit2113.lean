import OuterShiftBudget2033
import ThirdPurePlanOfGroupedNext
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
private def belowM2113 (x : Fin 8) (i : Fin 9) : ℕ := x.val+5+(if i.val=4 ∨ i.val=8 then 1 else 0)
private def belowd2113 (i : Fin 9) : Fin 2 := if i.val=3 ∨ i.val=4 ∨ i.val=7 ∨ i.val=8 then 1 else 0
private def belowA2113 (x : Fin 8) (i g : Fin 9) : ℕ := match i.val,g.val with
  | 0,3 => x.val+5
  | 1,4 => x.val+5
  | 2,5 => x.val+5
  | 5,8 => x.val+5
  | 6,0 => x.val+5
  | 3,1 => x.val+3
  | 4,3 => x.val+3
  | 7,6 => x.val+3
  | 8,7 => x.val+3
  | 3,2 => 2
  | 4,2 => 3
  | 7,2 => 2
  | 8,2 => 3
  | _,_ => 0
private def belowQ2113 (x : Fin 8) (j : Fin 2) (g : Fin 9) : ℕ :=
  if j.val=0 then
    (#[x.val+5,0,0,x.val+5,x.val+5,x.val+5,0,0,x.val+5] : Array ℕ)[g.val]!
  else (#[0,x.val+3,10,x.val+3,0,0,x.val+3,x.val+3,0] : Array ℕ)[g.val]!
private def belowB2113 (x : Fin 8) : ℕ := 2*(x.val+5)
private def belowC2113 (x : Fin 8) : ℕ := 2*(x.val+5)+8
private def belowR2113 (x : Fin 8) : ℕ := 9*(x.val+5)+2
private theorem belowRows2113 : ∀ (x : Fin 8) (i : Fin 9), (∑ g, belowA2113 x i g)=belowM2113 x i := by decide +kernel
private theorem belowCols2113 : ∀ (x : Fin 8) (j : Fin 2) (g : Fin 9),
    (∑ i : {i : Fin 9 // belowd2113 i=j}, belowA2113 x i.val g)=belowQ2113 x j g := by decide +kernel
private theorem belowChunks2113 : ∀ (x : Fin 8) (i g : Fin 9),
    belowA2113 x i g=0 ∨ (belowd2113 i).val+1≤belowA2113 x i g := by decide +kernel
private theorem belowLegal2113 : ∀ (x : Fin 8) (i g : Fin 9),
    0<belowA2113 x i g → i≠g ∧ finRotate 9 i≠g := by decide +kernel
private theorem belowTotal2113 : ∀ x : Fin 8, (∑ i,belowM2113 x i)=belowR2113 x := by decide +kernel
private theorem belowOwner2113 : ∀ (x : Fin 8) (g : Fin 9), belowM2113 x g≤belowB2113 x := by decide +kernel
private theorem belowCt2113 : ∀ (x : Fin 8) (g : Fin 9), belowM2113 x g+belowM2113 x ((finRotate 9).symm g)<belowC2113 x := by decide +kernel
private theorem belowFull2113 : ∀ (x : Fin 8) (g : Fin 9), belowB2113 x≤belowM2113 x g+belowM2113 x ((finRotate 9).symm g) := by decide +kernel
private theorem belowClass2113 : ∀ (x : Fin 8) (i : Fin 9), belowB2113 x-belowM2113 x (finRotate 9 i)+(belowd2113 i).val=belowM2113 x i := by decide +kernel
private def belowT2113 (x : Fin 8) (g : Fin 9) := belowC2113 x-(belowM2113 x g+belowM2113 x ((finRotate 9).symm g))
private theorem belowSize2113 : ∀ (x : Fin 8) (g : Fin 9) (j : Fin 2), 2*j.val+1≤belowT2113 x g := by decide +kernel
private theorem belowK2113 : ∀ (x : Fin 8) (g : Fin 9),
    (∑ j : Fin 2, (j.val+1)*((belowQ2113 x j g+belowT2113 x g-1)/belowT2113 x g)) ≤ belowB2113 x-belowM2113 x g := by decide +kernel
private theorem belowX2113 : ∀ (x : Fin 8) (g : Fin 9),
    ((((belowB2113 x-belowM2113 x g)*belowT2113 x g : ℕ)):ℤ) -
     ((belowR2113 x-belowM2113 x g-belowM2113 x ((finRotate 9).symm g) : ℕ):ℤ) ≤
     ((∑ j : Fin 2, j.val*belowQ2113 x j g : ℕ):ℤ) := by decide +kernel
theorem grid_9_below_split_ix2113 (x : Fin 8) : GridSpan 9 (belowB2113 x) (belowC2113 x) (belowR2113 x) := by
  let M := belowM2113 x
  let plan := purePlans98_of_grouped_next belowd2113 (belowA2113 x) M (belowQ2113 x) Fin.val
    (fun i g => i≠g ∧ finRotate 9 i≠g) (belowRows2113 x) (belowCols2113 x) (belowChunks2113 x) (belowLegal2113 x)
  refine grid_of_canonical_pure_physical_plan101 (by decide : 3≤9) M
    (roster_of_count102 M (belowTotal2113 x)) belowd2113 (belowQ2113 x) Fin.val plan
    (belowOwner2113 x) (belowCt2113 x) (belowFull2113 x) (belowClass2113 x)
    (belowSize2113 x) (belowK2113 x) ?_
  intro g
  rw [belowTotal2113 x]
  exact belowX2113 x g

theorem grid_9_even_short_below_split2113 {m : ℕ} (hm : 5≤m) (hm' : m≤12) :
    GridSpan 9 (2*m) (2*m+8) (9*m+2) := by
  let x : Fin 8 := ⟨m-5,by omega⟩
  have hx : x.val+5=m := by dsimp [x]; omega
  simpa only [belowB2113,belowC2113,belowR2113,hx] using grid_9_below_split_ix2113 x
#print axioms grid_9_even_short_below_split2113
end RectangularH3.EarlyTransport46
