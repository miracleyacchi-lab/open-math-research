import Mathlib.Data.Complex.Basic
import FBActualAffineCurvePEvalV14_2039
import FBActualAffineCurveGuardV14_2039
import FBChartOrbitProducerV11_2039
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false
noncomputable def FBActualCurveData.physical {a b r:Nat} {K R B:Type}
    {e:Fin a×Fin b ≃ Fin r⊕Fin (a*b-r)} {mark:K↪Fin r} :
    ∀ D:FBActualCurveData (R:=R) (B:=B) e mark,
    (∀u l,(D.F0*D.M0) u (.inl l)=0) →
    (∀u l,(D.G*D.M0+D.F0*D.M1) u (.inl l)=0) →
    FBPhysicalOrbitChart2039 (R:=R) (B:=B) mark e := fun D h0 h1 => {
  C:=D.chart
  X:=fbAffine D.X0 D.X1
  Y:=fbAffine D.Y0 D.Y1
  zeroRad:=D.chart_zero_rad h0 h1
  guardExact:=rfl
  radialRead:=by
    intro t
    rw [D.chart_M_eval]
    apply Matrix.ext
    intro l u
    change fbAffine D.X0 D.X1 t l (e.symm (e u)).1 * fbAffine D.Y0 D.Y1 t l (e.symm (e u)).2 = fbAffine D.X0 D.X1 t l u.1 * fbAffine D.Y0 D.Y1 t l u.2
    rw [Equiv.symm_apply_apply]
  privateL:=by
    intro t i j
    let row:HighRealRows2227 K R B:=.inl (i,j)
    let x:=fbAffine D.X0 D.X1 t (mark i)
    let y:=fbAffine D.Y0 D.Y1 t (mark i)
    let dx:=fbAffine D.DX0 D.DX1 t row
    let dy:=fbAffine D.DY0 D.DY1 t row
    refine ⟨dx,dy,?_⟩
    intro u
    rw [D.chart_P_eval]
    change x (e.symm (e u)).1*dy (e.symm (e u)).2+dx (e.symm (e u)).1*y (e.symm (e u)).2=x u.1*dy u.2+dx u.1*y u.2
    rw [Equiv.symm_apply_apply]
  privateR:=by
    intro t j i
    let row:HighRealRows2227 K R B:=.inr (.inl (j,i))
    let x:=fbAffine D.X0 D.X1 t (mark i)
    let y:=fbAffine D.Y0 D.Y1 t (mark i)
    let dx:=fbAffine D.DX0 D.DX1 t row
    let dy:=fbAffine D.DY0 D.DY1 t row
    refine ⟨dx,dy,?_⟩
    intro u
    rw [D.chart_P_eval]
    change x (e.symm (e u)).1*dy (e.symm (e u)).2+dx (e.symm (e u)).1*y (e.symm (e u)).2=x u.1*dy u.2+dx u.1*y u.2
    rw [Equiv.symm_apply_apply]
  shared:=by
    intro t ij u
    let x:=fbAffine D.X0 D.X1 t (mark ij.val.1)
    let y:=fbAffine D.Y0 D.Y1 t (mark ij.val.2)
    rw [D.chart_P_eval]
    change x (e.symm (e u)).1*y (e.symm (e u)).2+0=x u.1*y u.2
    rw [Equiv.symm_apply_apply,add_zero] }

theorem fbActualOrbit_of_affineData2039 {a b r:Nat} {K R B:Type} :
    ∀ (mark:K↪Fin r) (e:Fin a×Fin b ≃ Fin r⊕Fin (a*b-r))
    (base:HighRealRows2227 K R B×Fin (a*b-r)→ℂ),
    (∀s:HighRealRows2227 K R B×Fin (a*b-r)→ℂ, ∃D:FBActualCurveData (R:=R) (B:=B) e mark,
      D.M0.det≠0 ∧ ((D.F0*D.M0).submatrix id Sum.inr).det≠0 ∧
      (∀u l,(D.F0*D.M0) u (.inl l)=0) ∧
      (∀u l,(D.G*D.M0+D.F0*D.M1) u (.inl l)=0) ∧
      (∀j u,(D.F0*D.P0) u j=base (j,u)) ∧
      (∀j u,(D.F0*D.P1+D.G*D.P0) u j=s (j,u))) →
    QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) mark := by
  intro mark e base moves
  apply fbActualOrbit_of_physicalCharts2039 mark e base
  intro s
  obtain ⟨D,md,cd,h0,h1,hb,hs⟩:=moves s
  exact ⟨D.physical h0 h1,md,D.chart_guard_zero cd,hb,hs⟩
#check @FBActualCurveData.physical
#check @fbActualOrbit_of_affineData2039
#print axioms FBActualCurveData.physical
#print axioms fbActualOrbit_of_affineData2039
end RectangularH3.PaperPencil
