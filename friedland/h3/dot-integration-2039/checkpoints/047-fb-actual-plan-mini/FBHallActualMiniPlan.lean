import FBHallRows
import SelectedActualPlanMini2039

/- Actual original Plan arithmetic adapter, after exact mini selected provider replay. No GridSpan conclusion.
This stronger pure integral gate uses the actual allowed-cell Hall allocation,
not any unchecked per-point search. -/
namespace RectangularH3.Upper.Move.V24Integer
open Finset RectangularH3.DotFBWeighted
open scoped BigOperators

theorem plan_of_hall_rows {a b j E:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) : RectangularH3.Upper.Move.Plan a b j q := by
  classical
  obtain ⟨hm,hd,pos,top,po,uo,vo,total,count,fits,rows,gate⟩:=hit
  obtain ⟨U,V,hU,hV,dis,cols⟩:=balanced_hall_quota
    (a-(j+1)) (q o) j u v hm hd fits gate
  have U0 : U o=∅:=Finset.card_eq_zero.mp (by have h:=hU o;rw [uo] at h;omega)
  have V0 : V o=∅:=Finset.card_eq_zero.mp (by rw [hV o,vo])
  apply RectangularH3.Upper.Move.V24Integer.everyOutput (o:=o) (p:=p) (U:=U) (V:=V)
  unfold RectangularH3.Upper.Move.V24Integer.firstPlan
  refine ⟨top,po,U0,V0,count,cols,?_⟩
  intro i hi
  obtain ⟨pv,pj,cap,rank⟩:=rows i hi
  have h:=hU i
  exact ⟨dis i,by rw [hV i];exact pv,pj,by rw [hV i];omega,
    by rw [hV i];omega⟩
end RectangularH3.Upper.Move.V24Integer

#print axioms RectangularH3.Upper.Move.V24Integer.plan_of_hall_rows
