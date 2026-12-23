import FourPairedLabels1716
import FourPairedWIndex1716
import FourPairedDiagDegree1550
import FourPairedFactorEval1630
import FourPairedScaleTail1630
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

def pairedLeftRoots1716 {l q v:ℕ} (u:PairedSideSlot1716 l q v→ℂ) :
    Fin l→Fin (q-1)→ℂ:=fun j i=>u (Sum.inl (j,i))

def pairedRightRoots1716 {l q v:ℕ} (hv:v≤l) (u:PairedSideSlot1716 l q v→ℂ) :
    ∀j:Fin l,Fin (if j.val<l-v then 0 else 1)→ℂ :=
  fun j i=>u (Sum.inr (pairedWEquiv1716 hv ⟨j,i⟩))

def pairedLeftFactor1716 {l q v:ℕ} (u:PairedSideSlot1716 l q v→ℂ) :
    Matrix (Fin l) (Fin l) ℂ[X] :=
  pairedDiag1550 (pairedLeftRoots1716 u) (pairedDiagNormalize1550 (pairedLeftRoots1716 u))

def pairedRightFactor1716 {l q v:ℕ} (hv:v≤l) (u:PairedSideSlot1716 l q v→ℂ) :
    Matrix (Fin l) (Fin l) ℂ[X] :=
  pairedDiag1550 (pairedRightRoots1716 hv u) (pairedDiagNormalize1550 (pairedRightRoots1716 hv u))

def pairedSideCov1716 {l q v:ℕ} (hv:v≤l) (B:Matrix (Fin l) (Fin l) ℂ[X])
    (u:PairedSideSlot1716 l q v→ℂ) (a:PairedSideSlot1716 l q v) : Fin l→ℂ :=
  match a with
  | Sum.inl j => Pi.single j.1 1
  | Sum.inr i => fun j=>(((pairedLeftFactor1716 u*B).map (evalRingHom (u (Sum.inr i)))).adjugate)
      (pairedTailIndex1550 hv i) j

def pairedAllCov1716 {l q v:ℕ} (hv:v≤l) (B:Matrix (Fin l) (Fin l) ℂ[X])
    (u:PairedSideSlot1716 l q v→ℂ) (tB:Fin l→ℂ) (ζB:Fin l→Fin l→ℂ)
    (a:PairedFactorSlot1716 l q v) : Fin l→ℂ :=
  match a with
  | Sum.inl s=>pairedSideCov1716 hv B u s
  | Sum.inr i => ζB i ᵥ* ((pairedLeftFactor1716 u).map (evalRingHom (tB i)))⁻¹

/-- Original paired root side data, with the extra row restriction for
the actual L*B*R factor. The ordinary donor labels are K and the extra
partner labels are J. -/
structure PairedSideData1716 {l q v δ:ℕ} (hv:v≤l) (hδ:δ≤l)
    (B:Matrix (Fin l) (Fin l) ℂ[X]) (tB:Fin l→ℂ) where
  J : Fin δ↪PairedSideSlot1716 l q v
  K : Fin δ↪PairedSideSlot1716 l q v
  u : PairedSideSlot1716 l q v→ℂ
  dis : ∀s t,J s≠K t
  neZero : ∀a,u a≠0
  repeated : ∀s,u (J s)=u (K s)
  only : ∀a b,u a=u b→a=b∨(∃s,a=J s∧b=K s)∨(∃s,a=K s∧b=J s)
  sepB : ∀a j,u a≠tB j
  injL : ∀j,Function.Injective (pairedLeftRoots1716 u j)
  injR : ∀j,Function.Injective (pairedRightRoots1716 hv u j)
  sepLR : ∀a b,u (Sum.inl a)≠u (Sum.inr b)
  tail : Function.Injective
      (Matrix.of (fun i j=>pairedSideCov1716 hv B u (J i) (pairedTailIndex1550 hδ j))).mulVec

theorem paired_central_eval_nonzero1716 {l:ℕ} (B:Matrix (Fin l) (Fin l) ℂ[X])
    (t:Fin l→ℂ) (γ:ℂ) (hγ:γ≠0)
    (hDet:B.det=C γ*(∏i,(X-C (t i)))) (s:ℂ) (h:∀i,s≠t i):
    (B.map (evalRingHom s)).det≠0 := by
  classical
  change ((evalRingHom s).mapMatrix B).det≠0
  rw [←RingHom.map_det,hDet,map_mul,map_prod]
  simpa using mul_ne_zero hγ (Finset.prod_ne_zero_iff.mpr fun i _=>sub_ne_zero.mpr (h i))

#print axioms PairedSideData1716
#print axioms paired_central_eval_nonzero1716
end
end RectangularH3.Four.V24
