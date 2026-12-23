import EvenDivisorJointUnderfillSource1550
import EvenDivisorJointTail1550
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- §6.158–160 with prior fully killed partners, on the same actual
raw source. The Cramer kernel includes their ordinary compensations,
and the target-form ordinary tail is taken in that same raw chart.
This is a local receiving consumer, not yet §6.161 global tensor. -/
theorem underfill_joint_generic1550 {l q v s R q₀ N:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hR:0<R)
    (hm:q*l+v=(s+2)+2*(R+q₀*s)) (hLen:(R+2)*(q*l+v)<(s+2)*l)
    (hN:l+(s+1)/2≤q*l+v+N) (hBudget:(s+2)*l≤(R+2)*(q*l+v)+2*N) :
    let k:=s+2
    let B:=k+R+q₀*s
    let m:=q*l+v
    ∃ u:ℕ, Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 m l B→ℂ=>
        Generic (fun t:Fin m→ℂ=>
          Generic (fun g:(Fin q₀ × (Fin k × (Fin 2×Fin B)))→ℂ=>
            let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
            let ζ:=normalRawZ1442 p
            let G:=fun j:Fin q₀=>fun r hb=>g (j,r,hb)
            Function.Injective t ∧
            (∀ i,Function.Surjective (priorTest1550 t Y G i).mulVec) ∧
            ∃ w:Fin R→Fin m→PriorCols1550 m q₀→ℂ,
              (∀ j i,(priorTest1550 t Y G i).mulVec (w j i)=0) ∧
              Generic (fun a:NormalRaw1442 N l B→ℂ=>
                prefixSolution1442 (markedResidual1520 (jointTests1550 t ζ Y w u (rawP1302 z)))
                  (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
                  (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
                  (normalRawZ1442 a) (normalRawY1442 a) N=⊥))))) := by
  classical
  obtain ⟨p0,w0,u,ht0,hPrior,hw,hRank⟩:=
    joint_underfill_source1550 hl hq hv hvl hR hm hLen
  exact ⟨u,generic_joint_tail1550 p0 w0 u ht0 hPrior hw hRank (by omega) (by omega)
    (by omega) hBudget⟩
#print axioms underfill_joint_generic1550
end
end RectangularH3.EvenDivisor
