import FourPairedChain1550
import FourPairedProduct1550
import FourPairedProductDegree1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable section

/-- V24 §6.18–20 actual polynomial product consumed by the entire
interval chain.  All evaluations and tail tests concern the same M0,
which has the selected repeated-root diagonal factors and the central
cyclic linear factor.  This is the polynomial end of the physical
problem; the mark/partner perturbation must supply its tests. -/
theorem paired_product_chain_zero1630 {l q v k J δ n:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hδ:0<δ) (hδl:δ<l) (hEq:k*l=J*(q*l+v)+δ)
    (π:Equiv.Perm (Fin l)) (hπ:∀j,(π j).val=(j.val+v)%l)
    (β:Fin l→ℂ) (hβ:∀j,β j≠0)
    (tL:Fin l→Fin (q-1)→ℂ)
    (tR:∀j:Fin l,Fin (if j.val<l-v then 0 else 1)→ℂ)
    (htL:∀j i,tL j i≠0) (htR:∀j i,tR j i≠0)
    (hiL:∀j,Function.Injective (tL j)) (hiR:∀j,Function.Injective (tR j))
    (tB:Fin n→ℂ) (hiB:Function.Injective tB) (γ:ℂ) (hγ:γ≠0)
    (hDet:(cyclicPolyMatrix1338 π β (fun _=>1)).det=C γ*(∏s:Fin n,(X-C (tB s))))
    (hLB:∀j i s,tB s≠tL j i) (hLR:∀j i a r,tR a r≠tL j i)
    (hBR:∀j i s,tR j i≠tB s)
    (X₀:ℕ→Fin l→ℂ)
    (ζ:Fin δ→Fin l→ℂ)
    (hI:Function.Injective (Matrix.of (fun i j=>ζ i (pairedTailIndex1550 hδl.le j))).mulVec)
    (hTailTest:∀i,dotProduct (ζ i) (X₀ (k-1))=0) :
    let αL:=pairedDiagNormalize1550 tL
    let αR:=pairedDiagNormalize1550 tR
    let B:=cyclicPolyMatrix1338 π β (fun _=>1)
    let M:=pairedDiag1550 tL αL*B*pairedDiag1550 tR αR
    let f:=fun i=>intervalPoly1338 X₀ ((i*(q*l+v))/l)
       (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v)))
    (∀ i,i<J→∀j s,∃u:Fin l→ℂ,
      (M.map (evalRingHom (tL j s))).mulVec u=fun x=>(f i x).eval (tL j s)) →
    (∀ i,i<J→∀s,∃u:Fin l→ℂ,
      (M.map (evalRingHom (tB s))).mulVec u=fun x=>(f i x).eval (tB s)) →
    (∀ i,i<J→∀j s,∃u:Fin l→ℂ,
      (M.map (evalRingHom (tR j s))).mulVec u=fun x=>(f i x).eval (tR j s)) →
    ∀r,r<k→∀x,X₀ r x=0 := by
  dsimp only
  intro hEvalL hEvalB hEvalR
  let αL:=pairedDiagNormalize1550 tL
  let αR:=pairedDiagNormalize1550 tR
  let B:=cyclicPolyMatrix1338 π β (fun _=>1)
  let M:=pairedDiag1550 tL αL*B*pairedDiag1550 tR αR
  let b:=fun j=>αL (π j)*β j*αR j
  have hαL:∀j,αL j≠0 := fun j=>(paired_diag_normalize1550 tL htL j).1
  have hαR:∀j,αR j≠0 := fun j=>(paired_diag_normalize1550 tR htR j).1
  obtain ⟨hb,hDeg,hLead,h0⟩:=paired_product_leading1550 hq π β hβ tL tR htL htR
  apply paired_chain_tail_zero1550 hl hq hv hvl hJ hδ hδl hEq π hπ b hb M hDeg hLead h0 X₀ ?_ ζ hI hTailTest
  intro i hi
  exact paired_product_image1550 tL tR αL αR hiL hiR hαL hαR B tB hiB γ hγ hDet hLB hLR hBR _
    (hEvalL i hi) (hEvalB i hi) (hEvalR i hi)

#print axioms paired_product_chain_zero1630
end
end RectangularH3.Four.V24
