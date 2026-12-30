import FBShiftedHallRows
import FBHallExistingVerifier
/- SOURCE ONLY UNTESTED. Exact original firstPlan witness with the prescribed q,p and distinguished
row. Uses the source-only strengthened actual Hall allocation, no original predicate copied. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

theorem exists_firstPlan_of_shifted_hall_rows {a b j E:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:ShiftedHallRows a j E o q p u v) :
    ∃ U V:Fin b→Finset (Fin (a-(j+1))), RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V := by
  classical
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=hit
  obtain ⟨U,V,hU,hV,dis,cols⟩:=shifted_balanced_hall_quota
    (a-(j+1)) (q o) j u v hm hd fits gate
  have U0 : U o=∅:=Finset.card_eq_zero.mp (by have h:=hU o;rw [uo] at h;omega)
  have V0 : V o=∅:=Finset.card_eq_zero.mp (by rw [hV o,vo])
  refine ⟨U,V,?_⟩
  unfold RectangularH3.Upper.Move.V24Integer.firstPlan
  refine ⟨top,po,U0,V0,count,cols,?_⟩
  intro i hi
  obtain ⟨pv,pj,cap,rank⟩:=rows i hi
  have h:=hU i
  exact ⟨dis i,by rw [hV i];exact pv,pj,by rw [hV i];omega,
    by rw [hV i];omega⟩
local notation "verifiesV" => RectangularH3.Upper.Move.V24Integer.verifies
local notation "byteV" => RectangularH3.AppendixV.Table.byte
local notation "flagV" => RectangularH3.AppendixV.Table.flag
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "checkPlanV" => RectangularH3.AppendixR.Plans.checkPlan
local notation "doneV" => RectangularH3.Reduction980.done1161
/-- Numeric Hall certificate yields an actual encoded witness in the old
verifies predicate. No physical-bank or GridSpan theorem is invoked. -/
theorem shiftedHallRows_verifies {a b E j:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:ShiftedHallRows a j E o q p u v) (o0:o.val=0) (qd:q o<256) (jd:j<256) :
    ∃ Q P C D:ℕ, verifiesV a b E j (byteV Q) (byteV P) (flagV (a-(j+1)) C) (flagV (a-(j+1)) D)=true := by
  obtain ⟨U,V,first⟩:=exists_firstPlan_of_shifted_hall_rows hit
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=hit
  apply codes_of_firstPlan (by omega) o0 first pos total
  · intro i
    exact lt_of_le_of_lt (top i) qd
  · intro i
    by_cases h:i=o
    · rw [h,po];decide
    · exact lt_of_le_of_lt (rows i h).2.1 jd
/-- Consume actual encoded verifies and every literal original numerical and
window hypothesis. The original `done1161` existential is witnessed exactly;
no call to an inferred physical `allPlanV` or `GridSpan` is made. -/
theorem done1161_of_shifted_hall_rows {a b c j t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:ShiftedHallRows a j (deficitV a b c) o q p u v) (o0:o.val=0)
    (qd:q o<256) (jd:j<256)
    (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c) (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c := by
  obtain ⟨Q,P,C,D,cert⟩:=shiftedHallRows_verifies hit o0 qd jd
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
theorem done1161_of_shifted_hall_rows_small_a {a b c j t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:ShiftedHallRows a j (deficitV a b c) o q p u v) (o0:o.val=0) (abyte:a<256)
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
  exact done1161_of_shifted_hall_rows hit o0 qd jd ha ab edge big hj ka len room mass tj terminal screen

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.exists_firstPlan_of_shifted_hall_rows
#print axioms RectangularH3.DotFBWeighted.shiftedHallRows_verifies
#print axioms RectangularH3.DotFBWeighted.done1161_of_shifted_hall_rows
#print axioms RectangularH3.DotFBWeighted.done1161_of_shifted_hall_rows_small_a
