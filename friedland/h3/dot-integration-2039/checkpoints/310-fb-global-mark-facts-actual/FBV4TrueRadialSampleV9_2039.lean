import FBV4TrueRadialCellGeometryV9_2039

/- Exact evaluation of the one true global coordinate sample. The
   preceding cell geometry module is independent of polynomial eval.
   No rank computation or change of physical labels. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
local notation "MK" => Fin 6

theorem v4RadialSample_read (c:Fin 3) (l:V4Rad c) (t:V4A c×V4B c):
    ((v4TrueRadialMatrix c).map (MvPolynomial.eval (v4RadialSample c))) l t=
      if v4RadialSampleCell c l=t then 1 else 0:=by
  classical
  rcases h:(v4labelEquiv c).symm l with k|o
  · by_cases ha:t.1=v4axisA c (.inl k) <;> by_cases hb:t.2=v4axisB c (.inl k) <;>
      simp [v4TrueRadialMatrix,ambientRadial,v4Xr,v4Yr,h,v4RadialSampleCell,
        physicalFixedCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb,eq_comm]
  · have supp:v4blockB c (v4OrdRadialCell c o).2=v4blockO c o:=by
      simp [v4OrdRadialCell,v4blockB,v4blockO]
    have ex:eval (v4RadialSample c) (v4Xr c l t.1)=
        if t.1=(v4OrdRadialCell c o).1 then 1 else 0:=by
      rw [v4Xr,h,v4X,blockXPoly,MvPolynomial.eval_X]
      all_goals rfl
    have ey:eval (v4RadialSample c) (v4Yr c l t.2)=
        if t.2=(v4OrdRadialCell c o).2 then 1 else 0:=by
      by_cases hs:v4blockB c t.2=v4blockO c o
      · rw [v4Yr,h,v4Y,blockYPoly,if_pos hs,MvPolynomial.eval_X]
        all_goals rfl
      · have ne:t.2≠(v4OrdRadialCell c o).2:=fun e=>hs (e ▸ supp)
        rw [v4Yr,h,v4Y,blockYPoly,if_neg hs,map_zero,if_neg ne]
    change eval (v4RadialSample c) (v4Xr c l t.1*v4Yr c l t.2)=_
    rw [map_mul,ex,ey]
    have hp:v4RadialSampleCell c l=v4OrdRadialCell c o:=by
      simp [v4RadialSampleCell,h]
    rw [hp]
    have eq:v4OrdRadialCell c o=t ↔
        t.1=(v4OrdRadialCell c o).1 ∧ t.2=(v4OrdRadialCell c o).2:=by
      constructor
      · intro e
        exact ⟨congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩
      · intro e
        exact Prod.ext e.1.symm e.2.symm
    rw [eq]
    by_cases ha:t.1=(v4OrdRadialCell c o).1 <;> by_cases hb:t.2=(v4OrdRadialCell c o).2 <;> simp_all

/-- Exact full true global radial onto at actual pure coordinate marks. -/
theorem v4_true_radial_sample_onto (c:Fin 3):
    ∃u:V4Vars c→ℂ,Function.Surjective ((v4TrueRadialMatrix c).map (MvPolynomial.eval u)).mulVec :=by
  let e:V4Rad c↪(V4A c×V4B c):=⟨v4RadialSampleCell c,v4RadialSampleCell_injective c⟩
  refine ⟨v4RadialSample c,?_⟩
  have he:(v4TrueRadialMatrix c).map (MvPolynomial.eval (v4RadialSample c))=receiverSelect (K:=ℂ) e:=by
    ext l t
    exact v4RadialSample_read c l t
  rw [he]
  exact receiverSelect_onto e

#print axioms v4RadialSample_read
#print axioms v4_true_radial_sample_onto
end
end RectangularH3.FBOriginalV24
