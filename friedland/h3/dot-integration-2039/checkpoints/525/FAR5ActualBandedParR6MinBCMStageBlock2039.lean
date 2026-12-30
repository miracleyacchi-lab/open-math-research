import FAR5RestrictedArmAndStageProductsVR6MinBCMStageBlock2039
import FAR5ActualMarkDatR6MinBCM2039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {a b r q k p n0 W0 out E d L T : ℕ} [Fact (Nat.Prime p)]

/-- Actual original M.2 Part from a supplied finite stage certificate
on the literal Schur equation matrix. Every premise is a real mark/
selected-row table identity or an original band arithmetic/product;
in particular neither full tensor rank nor reduced injectivity is an
input. The checked local stage products certify injectivity. -/
theorem part_of_actual_banded_original2039
    (marks:(Fin q⊕Fin k)↪Fin r)
    (W:FACombo.ZRows k q) (x:FACombo.ZRows r a) (y:FACombo.ZRows r b)
    (radial:RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E)
      (castX (p:=p) x) (castY (p:=p) y))
    (arms:ArmCharts (L:=L) (d:=d) (X:=castX (p:=p) x) (Y:=castY (p:=p) y)
      radial.F (sharedMarks marks) (dedicatedMarks marks))
    (mix:Fin k→Matrix (Fin L) (Fin L) (ZMod p))
    (hL:0<L) (hd:0<d)
    (S:BandedStageData (K:=ZMod p) (m:=k*L) (n:=q*d) (T:=T))
    (rowBlock:Fin T→Fin k) (left right:Fin T→ℕ)
    (rowRead:∀s v,((blockEquiv k L hL).symm (S.original s v)).1=rowBlock s)
    (loRead:∀s,S.lo s=left s*d)
    (hiRead:∀s,S.lo s+S.len s=right s*d)
    (mask:∀s j,gamma (p:=p) W (rowBlock s) j≠0→left s≤j.val ∧ j.val<right s)
    (product:∀t,S.coef t*S.localInput
      (flatBlock hL hd (reducedCoupling radial.F arms.B (arms.mixedA mix) (gamma (p:=p) W))) t=S.localU t) :
      FACombo.Part a b r (q+k) k := by
  apply part_of_reduced_original_mixed marks W x y radial arms mix
  apply inj_of_flatBlock hL hd
  apply S.injective
  · exact reducedFlatOutside2039 radial.F arms.B (arms.mixedA mix) (gamma (p:=p) W)
      hL hd S rowBlock left right rowRead loRead hiRead mask
  · exact product

#print axioms part_of_actual_banded_original2039
end
end FACombo.R5
