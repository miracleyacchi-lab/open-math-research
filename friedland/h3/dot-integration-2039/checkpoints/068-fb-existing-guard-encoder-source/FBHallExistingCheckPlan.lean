import FBHallExistingVerifier
/- SOURCE candidate pending exact preflight/strict/K. Direct symbolic positive
membership in the original existing done1161 guard, not a new true cut. -/
namespace RectangularH3.DotFBWeighted
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "checkPlanV" => RectangularH3.AppendixR.Plans.checkPlan
local notation "doneV" => RectangularH3.Reduction980.done1161

/-- Consume actual encoded verifies and every literal original numerical and
window hypothesis. The original `done1161` existential is witnessed exactly;
no call to an inferred physical `allPlanV` or `GridSpan` is made. -/
theorem done1161_of_hall_rows {a b c j t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j (deficitV a b c) o q p u v) (o0:o.val=0)
    (qd:q o<256) (jd:j<256)
    (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c) (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c := by
  obtain ⟨Q,P,C,D,cert⟩:=hallRows_verifies hit o0 qd jd
  let z:ℕ×ℕ×ℕ×ℕ:=(Q,P,C,D)
  have ok:checkPlanV (((a,b,c,expectedV a b c,deficitV a b c),j,t,z):
      (ℕ×ℕ×ℕ×ℕ×ℕ)×ℕ×ℕ×(ℕ×ℕ×ℕ×ℕ))=true:=by
    unfold RectangularH3.AppendixR.Plans.checkPlan
    dsimp only
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,cert⟩,screen⟩
    exact decide_eq_true ⟨rfl,rfl,ha,ab,edge,big,hj,ka,len,room,mass,tj,terminal⟩
  unfold RectangularH3.Reduction980.done1161
  apply Or.inr
  unfold RectangularH3.Reduction980.wide1161
  exact Or.inl ⟨deficitV a b c,j,t,z,ok⟩

/-- In the actual small-axis finite window, byte bounds are automatic: an
ordinary row exists (b≥7) and its literal cap contains q o, so q o≤a<256;
j+1<a likewise pays the p bytes. This only removes redundant numeric bounds. -/
theorem done1161_of_hall_rows_small_a {a b c j t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j (deficitV a b c) o q p u v) (o0:o.val=0) (abyte:a<256)
    (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c) (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c := by
  have data:=hit
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=data
  let i:Fin b:=⟨1,by omega⟩
  have ne:i≠o:=by
    intro h
    have e:=congrArg Fin.val h
    change 1=o.val at e
    omega
  have cap: p i+u i+v i+q o≤a:=(rows i ne).2.2.1
  have qd:q o<256:=by omega
  have jd:j<256:=by omega
  exact done1161_of_hall_rows hit o0 qd jd ha ab edge big hj ka len room mass tj terminal screen

/-- At the actual original high rank-window endpoint, old paid membership
excludes the exact old box. This elementary implication preserves all guards
and NEVER asserts new true residual counts. -/
theorem no_box1160_of_done1161 (S:ℕ→ℕ→ℕ→Prop) (a b r:ℕ)
    (h:doneV a b (RectangularH3.Backwards107.smallRankHigh0225 a b r)) :
    ¬RectangularH3.Reduction980.box1160 doneV S a b r := by
  unfold RectangularH3.Reduction980.box1160
  exact fun hbox=>hbox.2 h
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.done1161_of_hall_rows
#print axioms RectangularH3.DotFBWeighted.done1161_of_hall_rows_small_a
#print axioms RectangularH3.DotFBWeighted.no_box1160_of_done1161
