import ResearchVerification.Friedland.SquareH2.PackedHeadCoreGlue
import ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedLocal0
import ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedLocal1
import ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedLocal2
import ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedLocal3
import ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedStack
import ResearchVerification.Friedland.SquareH2.OddHeadCore912FixedCrosses

namespace ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedFinal
open Matrix HeadCoreFactorPort
open OddHeadCore912Fixed (D o choose ox crosses)
open HeadCoreFiniteKernel (F modM)
open PackedHeadCoreGlue (border zeroBorder stack)

private def C : Matrix (Fin 102) (Fin 144) F :=
  modM (coreMatrix (a:=9) (q:=4) (h:=4) (k:=6) D)
private def A (i : Fin 4) : Matrix (Fin 213) (Fin 324) F :=
  modM (localMatrix (a:=9) (h:=4) (k:=6) D i)
private def O (i : Fin 4) (j : Fin 180) : Fin 213 :=
  o i ⟨j.val, by have hj := j.isLt; change j.val < 213; omega⟩
private def V (i : Fin 4) : Matrix (Fin 180) (Fin 180) F :=
  if i=0 then OddHeadCore912PackedLocal0.V else
  if i=1 then OddHeadCore912PackedLocal1.V else
  if i=2 then OddHeadCore912PackedLocal2.V else OddHeadCore912PackedLocal3.V
private def Q (i : Fin 4) : Matrix (Fin 33) (Fin 213) F :=
  if i=0 then OddHeadCore912PackedLocal0.Q else
  if i=1 then OddHeadCore912PackedLocal1.Q else
  if i=2 then OddHeadCore912PackedLocal2.Q else OddHeadCore912PackedLocal3.Q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem border_products (i : Fin 4) :
    V i * border (c:=144) (A i) (O i) = 1 := by
  fin_cases i
  · exact OddHeadCore912PackedLocal0.borderProduct
  · exact OddHeadCore912PackedLocal1.borderProduct
  · exact OddHeadCore912PackedLocal2.borderProduct
  · exact OddHeadCore912PackedLocal3.borderProduct

/- Definitional comparison of independently emitted residual rows is mandatory.
The following equalities cannot be replaced with an assumed numerical match. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem residual_products (i : Fin 4) :
    Q i * A i = zeroBorder (b:=180) (OddHeadCore912PackedStack.R i) := by
  fin_cases i
  · exact OddHeadCore912PackedLocal0.residualProduct
  · exact OddHeadCore912PackedLocal1.residualProduct
  · exact OddHeadCore912PackedLocal2.residualProduct
  · exact OddHeadCore912PackedLocal3.residualProduct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mod_kernels (v : Fin 144 → F) (z : Fin 4 → Fin 180 → F)
    (hc : C.mulVec v=0)
    (ha : ∀ i,(A i).mulVec (HeadCoreFiniteKernel.localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 :=
  PackedHeadCoreGlue.local_zero (s:=102) (h:=4) (b:=180) (c:=144) (l:=213) (t:=33)
    C A O V Q OddHeadCore912PackedStack.R choose
    OddHeadCore912PackedStack.W border_products residual_products
    OddHeadCore912PackedStack.stackProduct v z hc ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_12 : SquareWidthAnchors.BoundedSquare 9 12 := by
  have hm : 12 = 4*2+4 := by decide
  have hr : SquareWidthAnchors.expected 9 12 = 4*9+6 := by decide
  let eb : Axis 4 4 ≃ Fin 12 := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point 4 9 6 ≃ Fin (SquareWidthAnchors.expected 9 12) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  have hS : GenericSquareGrowth.Spans (Fin 9) (Axis 4 4) (Point 4 9 6) := by
    apply FixedHeadCoreFactorPort.spans_of_kernels D
    · exact HeadCoreJointLift.complex_local_zero (coreMatrix (q:=4) D) (localMatrix D) mod_kernels
    · intro b c hbc
      exact FixedHeadCoreCheck.cross_zero _ (ox b c) (crosses b c hbc)
  exact GenericSquareGrowth.bounded_of_spans 9 12
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm hS)

#print axioms square_12
end ResearchVerification.Friedland.SquareH2.OddHeadCore912PackedFinal
