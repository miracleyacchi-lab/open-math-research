import FBActualAffineCurveLemmasV7_2039
import FBChartOrbitProducerV11_2039

/- The already literal physical affine factor/direction polynomials give
   the actual original chart and the original all-q orbit. -/
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
noncomputable section
section Coefficients
variable {a b r:Nat} {K R B:Type}
local notation "E" => Fin (a*b-r)
local notation "U" => Fin a×Fin b
local notation "W" => Fin r⊕E
local notation "J" => HighRealRows2227 K R B
namespace FBActualCurveData
variable {e:U≃W} {mark:K↪Fin r}

/-- The data from one actual local-solve deformation now instantiate the
    exact physical chart.  Its factors are affine in the original axes,
    with explicit varying directions for each private row. -/
noncomputable def physical (D:FBActualCurveData (R:=R) (B:=B) e mark)
    (h0:∀ u l,(D.F0*D.M0) u (.inl l)=0)
    (h1:∀ u l,(D.G*D.M0+D.F0*D.M1) u (.inl l)=0) : FBPhysicalOrbitChart2039 mark e where
  C:=D.chart
  X:=fbAffine D.X0 D.X1
  Y:=fbAffine D.Y0 D.Y1
  zeroRad:=D.chart_zero_rad h0 h1
  guardExact:=rfl
  radialRead:=by
    intro t
    rw [D.chart_M_eval]
    ext l u
    simp [fbFrameCoeff,SharedSpine.highRadial2135]
  privateL:=by
    intro t i j
    refine ⟨fbAffine D.DX0 D.DX1 t (.inl (i,j)),fbAffine D.DY0 D.DY1 t (.inl (i,j)),?_⟩
    intro u
    rw [D.chart_P_eval]
    simp [fbRecordLeft,fbRecordRight]
  privateR:=by
    intro t j i
    refine ⟨fbAffine D.DX0 D.DX1 t (.inr (.inl (j,i))),fbAffine D.DY0 D.DY1 t (.inr (.inl (j,i))),?_⟩
    intro u
    rw [D.chart_P_eval]
    simp [fbRecordLeft,fbRecordRight]
  shared:=by
    intro t ij u
    rw [D.chart_P_eval]
    simp [fbRecordLeft,fbRecordRight]
end FBActualCurveData

/-- Actual local deformation equations at a single fixed common record
    give the exact original broad numerical orbit.  The hypotheses are
    precisely the physical full-frame, genuine quotient, radial derivative
    and desired record slope conditions; no rational curve-membership
    oracle is left. -/
theorem fbActualOrbit_of_affineData2039 (mark:K↪Fin r) (e:U≃W) (base:J×E→ℂ)
    (moves:∀s:J×E→ℂ,∃D:FBActualCurveData (R:=R) (B:=B) e mark,
      D.M0.det≠0 ∧ ((D.F0*D.M0).submatrix id Sum.inr).det≠0 ∧
      (∀u l,(D.F0*D.M0) u (.inl l)=0) ∧
      (∀u l,(D.G*D.M0+D.F0*D.M1) u (.inl l)=0) ∧
      (∀j u,(D.F0*D.P0) u j=base (j,u)) ∧
      (∀j u,(D.F0*D.P1+D.G*D.P0) u j=s (j,u))) :
    QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) mark := by
  apply fbActualOrbit_of_physicalCharts2039 mark e base
  intro s
  obtain ⟨D,md,cd,h0,h1,hb,hs⟩:=moves s
  exact ⟨D.physical h0 h1,md,D.chart_guard_zero cd,hb,hs⟩
end Coefficients

#print axioms FBActualCurveData.physical
#print axioms fbActualOrbit_of_affineData2039
end
end RectangularH3.PaperPencil
