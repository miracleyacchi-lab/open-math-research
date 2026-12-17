import ThirdRunGrid107

/-! Additional certified rows of the *same* geometric theorem.
These 28 rows are disjoint from the original compact donor catalog.
They do not import packet records or numeric masks. -/
namespace RectangularH3.EarlyTransport46.ThirdSegment107

structure Supplemental where
  row : Row
  band : ℕ

def Supplemental.extent (e : Supplemental) : Run :=
  ⟨e.row.a,e.row.p,e.row.l,e.row.u,[e.row]⟩

def extraRows : List Supplemental := [
  ⟨⟨9,1,2,42,42,8,142,590,35,24,5,4,0,2⟩,4⟩,
  ⟨⟨10,0,7,43,43,8,168,696,42,23,6,4,3,4⟩,4⟩,
  ⟨⟨10,1,2,44,45,7,147,693,40,23,6,4,0,2⟩,4⟩,
  ⟨⟨10,1,2,46,47,7,163,729,41,24,6,4,0,2⟩,4⟩,
  ⟨⟨11,0,8,32,32,7,148,619,31,21,6,5,3,5⟩,4⟩,
  ⟨⟨13,0,9,39,40,8,148,845,42,21,8,5,4,5⟩,5⟩,
  ⟨⟨13,0,9,41,44,7,194,963,45,23,8,5,4,5⟩,5⟩,
  ⟨⟨14,1,3,44,46,7,198,1046,40,26,8,6,0,3⟩,6⟩,
  ⟨⟨15,0,10,48,58,8,186,1379,62,26,10,5,5,5⟩,6⟩,
  ⟨⟨15,1,3,47,48,7,196,1136,42,25,9,6,0,3⟩,6⟩,
  ⟨⟨15,1,3,49,52,7,220,1244,46,27,9,6,0,3⟩,6⟩,
  ⟨⟨16,1,3,56,60,7,264,1510,54,29,10,6,0,3⟩,7⟩,
  ⟨⟨17,1,3,57,58,8,200,1468,53,26,11,6,0,3⟩,7⟩,
  ⟨⟨17,1,3,59,68,7,258,1792,62,31,11,6,0,3⟩,7⟩,
  ⟨⟨19,0,13,50,54,7,346,1787,56,28,12,7,6,7⟩,8⟩,
  ⟨⟨19,1,3,66,66,8,214,1808,62,26,13,6,0,3⟩,8⟩,
  ⟨⟨21,0,14,62,63,7,456,2232,65,29,14,7,7,7⟩,9⟩,
  ⟨⟨21,1,4,63,63,7,388,2129,55,31,13,8,0,4⟩,9⟩,
  ⟨⟨22,1,4,61,62,7,305,2145,56,29,14,8,0,4⟩,9⟩,
  ⟨⟨23,1,4,77,77,7,508,2783,69,34,15,8,0,4⟩,10⟩,
  ⟨⟨24,0,16,60,64,7,465,2639,68,30,16,8,8,8⟩,10⟩,
  ⟨⟨24,1,4,70,74,8,293,2683,69,31,16,8,0,4⟩,10⟩,
  ⟨⟨26,0,17,71,77,7,574,3346,81,32,18,8,9,8⟩,11⟩,
  ⟨⟨26,1,4,78,86,8,301,3313,81,33,18,8,0,4⟩,11⟩,
  ⟨⟨29,0,19,69,71,7,586,3520,77,31,20,9,10,9⟩,12⟩,
  ⟨⟨31,0,20,80,81,7,708,4196,87,32,22,9,11,9⟩,13⟩,
  ⟨⟨31,1,5,81,81,8,366,3805,75,33,21,10,0,5⟩,13⟩,
  ⟨⟨33,1,5,92,92,7,506,4596,86,35,23,10,0,5⟩,14⟩]

def supplementHit (a b : ℕ) : Bool := extraRows.any (fun e => hit a b e.extent)

theorem extra_valid : extraRows.all (fun e => decide (Valid e.row)) = true := by decide +kernel

theorem extra_width_count :
    extraRows.length=28 ∧ (extraRows.map (fun e => e.row.u+1-e.row.l)).sum=95 := by
  decide +kernel

theorem supplement_grid {a b : ℕ} (h : supplementHit a b = true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨e,he,eh⟩ := List.any_eq_true.mp h
  obtain ⟨ha,hp,hl,hu⟩ := of_decide_eq_true eh
  have hv := of_decide_eq_true (List.all_eq_true.mp extra_valid e he)
  have hh := grid e.row hv hl hu
  change e.row.a=a at ha
  change e.row.p=b%2 at hp
  have hb : 2*((b+1)/2)-e.row.p=b := by omega
  dsimp only at hh
  rwa [ha,hb] at hh

def extendsCatalog (a b : ℕ) : Bool := covers a b || supplementHit a b

theorem grid_of_extendsCatalog {a b : ℕ} (h : extendsCatalog a b = true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  simp only [extendsCatalog,Bool.or_eq_true] at h
  exact h.elim catalog_grid supplement_grid

#print axioms supplement_grid
#print axioms grid_of_extendsCatalog
end RectangularH3.EarlyTransport46.ThirdSegment107
