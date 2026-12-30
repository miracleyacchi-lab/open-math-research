import FBHallActualMiniPlan
/- Exact original firstPlan witness with the prescribed q,p and distinguished
row. Uses the already-accepted Hall allocation, no original predicate copied. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

theorem exists_firstPlan_of_hall_rows {a b j E:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) :
    ∃ U V:Fin b→Finset (Fin (a-(j+1))), RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V := by
  classical
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=hit
  obtain ⟨U,V,hU,hV,dis,cols⟩:=balanced_hall_quota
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
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.exists_firstPlan_of_hall_rows
