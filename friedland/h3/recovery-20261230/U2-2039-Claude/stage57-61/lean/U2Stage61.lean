import U2Stage60
import U2Central58
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

abbrev Pt61 (a b r:ℕ):= IBPt (@prev59 a) (shared59 b r) (spare59 b r)

theorem points61 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) : Fintype.card (Pt61 a b r)=r := by
  simp only [Pt61,IBPt,Lab,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin]
  refine Eq.trans ?_ (counts59 (by omega:0<a) r)
  apply Finset.sum_congr rfl
  intro i _
  have := (sizes59 ha lo up i).1
  omega

def Plan61 (a b c r:ℕ):Prop:=∃ (lc uo vsc:Pt61 a b r→ℂ) (dst:Pt61 a b r→Fin a),
 (∀j u,j≠u→j.1=u.1→lc j≠lc u ∨ uo j≠uo u) ∧
 (∀j u,j.1=u.1→lc j=lc u→dst j=dst u) ∧
 ∀g,∃(y:Pt61 a b r→Fin b→ℂ) (X:∀i:Fin a,Fin (shared59 b r i)→Fin b→ℂ) (z:Pt61 a b r→Fin c→ℂ),
  BlockOK y X ∧ span ℂ (recvSet Sigma.fst next59 lc uo vsc dst y z (fun u=>WspC y (X u.1) u.1)
    (Prod.fst : Pt61 a b r × Fin a→_) Prod.snd g)=⊤

theorem planGrid61 (ha:3≤a) (hc:0<c) (lo:a*b≤2*r) (up:3*r≤a*(2*b))
    (plan:Plan61 a b c r) : GridSpan a b c r:=by
  obtain ⟨lc,uo,vsc,dst,dist,same,recv⟩:=plan
  have big:=send58 hc (fun i=>(cycle59 ha i).1) (fun i=>(cycle59 ha i).2.2.1)
    (fun i=>(cycle59 ha i).2.2.2.1) (fun i=>(cycle59 ha i).2.2.2.2)
    (fun i=>(sizes59 ha lo up i).2) lc uo vsc dst dist same
    (Prod.fst : Pt61 a b r × Fin a→_) Prod.snd recv
  change ComplexSpan a b c (Fintype.card (Pt61 a b r)) at big
  rw [points61 ha lo up] at big
  exact grid_of_complex big

theorem close_of_receivers61
    (plans:∀ {a b c:ℕ}, Strict a b c → base a b c → large60 a b c → Plan61 a b c (expected a b c))
    (remaining:secondPort1113 (onBand base finite60)) :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) :=by
  apply target60.mpr
  refine ⟨?_,remaining⟩
  intro a b c st g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨ha,hc,lo,up⟩:=scale60 st g.1.1 g.1.2
  exact planGrid61 ha hc lo up (plans st g.1.1 g.1.2)

#print axioms points61
#print axioms planGrid61
#check close_of_receivers61
#print axioms close_of_receivers61
end
end RectangularH3.U2Jan
