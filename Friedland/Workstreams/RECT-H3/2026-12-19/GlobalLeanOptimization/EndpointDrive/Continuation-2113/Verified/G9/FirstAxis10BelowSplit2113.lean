import OuterShiftBudget2033
import ThirdPurePlanOfGroupedNext
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
private def belowTenM2113 (x : Fin 3) (i : Fin 10) : ℕ := x.val+5+(if i.val=4 ∨ i.val=9 then 1 else 0)
private def belowTend2113 (i : Fin 10) : Fin 2 := if i.val=3 ∨ i.val=4 ∨ i.val=8 ∨ i.val=9 then 1 else 0
private def belowTenA2113 (x : Fin 3) (i g : Fin 10) : ℕ := match i.val,g.val with
  | 0,3 => x.val+5
  | 1,4 => x.val+5
  | 2,5 => x.val+5
  | 5,8 => x.val+5
  | 6,9 => x.val+5
  | 7,0 => x.val+5
  | 3,1 => x.val+3
  | 4,3 => x.val+3
  | 8,6 => x.val+3
  | 9,8 => x.val+3
  | 3,2 => 2
  | 4,2 => 3
  | 8,7 => 2
  | 9,7 => 3
  | _,_ => 0
private def belowTenQ2113 (x : Fin 3) (j : Fin 2) (g : Fin 10) : ℕ :=
  if j.val=0 then
    (#[x.val+5,0,0,x.val+5,x.val+5,x.val+5,0,0,x.val+5,x.val+5] : Array ℕ)[g.val]!
  else (#[0,x.val+3,5,x.val+3,0,0,x.val+3,5,x.val+3,0] : Array ℕ)[g.val]!
private def belowTenB2113 (x : Fin 3) : ℕ := 2*(x.val+5)
private def belowTenC2113 (x : Fin 3) : ℕ := 2*(x.val+5)+9
private def belowTenR2113 (x : Fin 3) : ℕ := 10*(x.val+5)+2
private theorem belowTenRows2113 : ∀ (x : Fin 3) (i : Fin 10), (∑ g, belowTenA2113 x i g)=belowTenM2113 x i := by decide +kernel
private theorem belowTenCols2113 : ∀ (x : Fin 3) (j : Fin 2) (g : Fin 10),
    (∑ i : {i : Fin 10 // belowTend2113 i=j}, belowTenA2113 x i.val g)=belowTenQ2113 x j g := by decide +kernel
private theorem belowTenChunks2113 : ∀ (x : Fin 3) (i g : Fin 10),
    belowTenA2113 x i g=0 ∨ (belowTend2113 i).val+1≤belowTenA2113 x i g := by decide +kernel
private theorem belowTenLegal2113 : ∀ (x : Fin 3) (i g : Fin 10),
    0<belowTenA2113 x i g → i≠g ∧ finRotate 10 i≠g := by decide +kernel
private theorem belowTenTotal2113 : ∀ x : Fin 3, (∑ i,belowTenM2113 x i)=belowTenR2113 x := by decide +kernel
private theorem belowTenOwner2113 : ∀ (x : Fin 3) (g : Fin 10), belowTenM2113 x g≤belowTenB2113 x := by decide +kernel
private theorem belowTenCt2113 : ∀ (x : Fin 3) (g : Fin 10), belowTenM2113 x g+belowTenM2113 x ((finRotate 10).symm g)<belowTenC2113 x := by decide +kernel
private theorem belowTenFull2113 : ∀ (x : Fin 3) (g : Fin 10), belowTenB2113 x≤belowTenM2113 x g+belowTenM2113 x ((finRotate 10).symm g) := by decide +kernel
private theorem belowTenClass2113 : ∀ (x : Fin 3) (i : Fin 10), belowTenB2113 x-belowTenM2113 x (finRotate 10 i)+(belowTend2113 i).val=belowTenM2113 x i := by decide +kernel
private def belowTenT2113 (x : Fin 3) (g : Fin 10) := belowTenC2113 x-(belowTenM2113 x g+belowTenM2113 x ((finRotate 10).symm g))
private theorem belowTenSize2113 : ∀ (x : Fin 3) (g : Fin 10) (j : Fin 2), 2*j.val+1≤belowTenT2113 x g := by decide +kernel
private theorem belowTenK2113 : ∀ (x : Fin 3) (g : Fin 10),
    (∑ j : Fin 2, (j.val+1)*((belowTenQ2113 x j g+belowTenT2113 x g-1)/belowTenT2113 x g)) ≤ belowTenB2113 x-belowTenM2113 x g := by decide +kernel
private theorem belowTenX2113 : ∀ (x : Fin 3) (g : Fin 10),
    ((((belowTenB2113 x-belowTenM2113 x g)*belowTenT2113 x g : ℕ)):ℤ) -
     ((belowTenR2113 x-belowTenM2113 x g-belowTenM2113 x ((finRotate 10).symm g) : ℕ):ℤ) ≤
     ((∑ j : Fin 2, j.val*belowTenQ2113 x j g : ℕ):ℤ) := by decide +kernel
theorem grid_10_below_split_ix2113 (x : Fin 3) : GridSpan 10 (belowTenB2113 x) (belowTenC2113 x) (belowTenR2113 x) := by
  let M := belowTenM2113 x
  let plan := purePlans98_of_grouped_next belowTend2113 (belowTenA2113 x) M (belowTenQ2113 x) Fin.val
    (fun i g => i≠g ∧ finRotate 10 i≠g) (belowTenRows2113 x) (belowTenCols2113 x) (belowTenChunks2113 x) (belowTenLegal2113 x)
  refine grid_of_canonical_pure_physical_plan101 (by decide : 3≤10) M
    (roster_of_count102 M (belowTenTotal2113 x)) belowTend2113 (belowTenQ2113 x) Fin.val plan
    (belowTenOwner2113 x) (belowTenCt2113 x) (belowTenFull2113 x) (belowTenClass2113 x)
    (belowTenSize2113 x) (belowTenK2113 x) ?_
  intro g
  rw [belowTenTotal2113 x]
  exact belowTenX2113 x g

theorem grid_10_even_short_below_split2113 {m : ℕ} (hm : 5≤m) (hm' : m≤7) :
    GridSpan 10 (2*m) (2*m+9) (10*m+2) := by
  let x : Fin 3 := ⟨m-5,by omega⟩
  have hx : x.val+5=m := by dsimp [x]; omega
  simpa only [belowTenB2113,belowTenC2113,belowTenR2113,hx] using grid_10_below_split_ix2113 x
#print axioms grid_10_even_short_below_split2113
end RectangularH3.EarlyTransport46
