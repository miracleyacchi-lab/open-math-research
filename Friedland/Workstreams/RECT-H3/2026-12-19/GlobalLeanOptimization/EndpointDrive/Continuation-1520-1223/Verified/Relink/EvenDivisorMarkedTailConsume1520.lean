import EvenDivisorMarkedGeneric1520
import EvenDivisorActualMarkedKernel1520
import EvenDivisorActualTail1442
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Simultaneous actual marked rank and ordinary-tail elimination.
The exact selected marked rows supply both the initial dimension
budget and the actual preceding ordinary tests. The free quotient
and marked Y/Z and slopes are chosen in one nested polynomial open.
Additional points are selected only after the marked kernel is fixed.
This is the literal §6.159→6.160 consumer, prior to moving back to
all source planes in §6.161. -/
theorem generic_marked_tail_consume1520 {D m B k l N:ℕ}
    {J:Type*} [Fintype J] (sel:J↪PaperTestRows1405 D m)
    (hOrd:∀ h:Fin 2,∀ i:Fin m,∃ j:J,sel j=(.inl h,i))
    (p0:MarkedRaw1520 m l B k→ℂ) (w0:Fin D→Fin m→ℂ) (u:ℕ)
    (ht0:Function.Injective (markedRawT1520 p0))
    (hY:Function.Surjective (markedRawY1520 p0).mulVec)
    (hw:∀j,(markedRawY1520 p0).mulVec (w0 j)=0)
    (hRank:Function.Surjective ((paperRawQuotientTests1405
      (markedRawT1520 p0) (markedRawZ1520 p0) (markedRawY1520 p0) w0 u (markedRawP1520 p0)).submatrix sel id).mulVec)
    (hk:0<k) (hb:k<B) (hN:l+(k-1)/2≤m+N) (hBudget:k*l≤Fintype.card J+2*N) :
    Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 m l B→ℂ=>
        Generic (fun t:Fin m→ℂ => ∃ w:Fin D→Fin m→ℂ,
          let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
          let ζ:=normalRawZ1442 p
          let A:Submodule ℂ (Form1442 l k):=markedResidual1520
            ((paperRawQuotientTests1405 t ζ Y w u (rawP1302 z)).submatrix sel id)
          Function.Injective t ∧ Function.Surjective Y.mulVec ∧ (∀ j,Y.mulVec (w j)=0) ∧
          Generic (fun a:NormalRaw1442 N l B→ℂ=>
            prefixSolution1442 A (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
              (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
              (normalRawZ1442 a) (normalRawY1442 a) N=⊥)))) := by
  classical
  let markCond (a:MarkedRaw1520 m l B k→ℂ):Prop :=
    Function.Injective (markedRawT1520 a) ∧ Function.Surjective (markedRawY1520 a).mulVec ∧
      ∃ w:Fin D→Fin m→ℂ,(∀j,(markedRawY1520 a).mulVec (w j)=0) ∧
      Function.Surjective ((paperRawQuotientTests1405
        (markedRawT1520 a) (markedRawZ1520 a) (markedRawY1520 a) w u (markedRawP1520 a)).submatrix sel id).mulVec
  have hG:Generic markCond:=generic_marked_selected1520 sel p0 w0 u ht0 hY hw hRank
  have hG1 : Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun rest:NormalRaw1442 m l B⊕Fin m→ℂ=>markCond (Sum.elim z rest))) := by
    apply generic_fibre1442
    apply hG.mono
    intro p h
    have he:Sum.elim (p∘Sum.inl) (p∘Sum.inr)=p:=by
      funext a;cases a <;> rfl
    rwa [he]
  have hG2 : Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 m l B→ℂ=>
        Generic (fun t:Fin m→ℂ=>markCond (Sum.elim z (Sum.elim p t))))) := by
    apply hG1.mono
    intro z hz
    apply generic_fibre1442
    apply hz.mono
    intro p h
    have he:Sum.elim (p∘Sum.inl) (p∘Sum.inr)=p:=by
      funext a;cases a <;> rfl
    rwa [he]
  have hTail := generic_even_actual_tail1442 (m:=m) (N:=N) (l:=l) hk hb hN
  apply (hG2.and hTail).mono
  intro z hz
  apply (hz.1.and hz.2).mono
  intro p hp
  apply hp.1.mono
  intro t ht
  dsimp only [markCond] at ht
  obtain ⟨ht0',hY',w,hw',hS⟩:=ht
  let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
  let ζ:=normalRawZ1442 p
  let P:=rawP1302 z
  let A:Submodule ℂ (Form1442 l k):=markedResidual1520
    ((paperRawQuotientTests1405 t ζ Y w u P).submatrix sel id)
  have hS' : Function.Surjective ((paperRawQuotientTests1405 t ζ Y w u P).submatrix sel id).mulVec:=hS
  have hdim:=markedResidual_dim1520 _ hS'
  have hA:Module.finrank ℂ A≤2*N:=by
    change Module.finrank ℂ A+Fintype.card J=k*l at hdim
    omega
  have hOrd' : ∀ (F:A) i,dotProduct (F.val (ζ i)) (evenPencilBlock1442 P 0*ᵥnormalRawY1442 p i)=0 ∧
      dotProduct (F.val (ζ i)) (evenPencilBlock1442 P 1*ᵥnormalRawY1442 p i)=0 := by
    intro F i
    have h0:=markedResidual_ordinary1520 sel t ζ Y w u P hOrd F 0 i
    have h1:=markedResidual_ordinary1520 sel t ζ Y w u P hOrd F 1 i
    exact ⟨h0,h1⟩
  exact ⟨w,ht0',hY',hw',hp.2 A hA hOrd'⟩

#print axioms generic_marked_tail_consume1520
end
end RectangularH3.EvenDivisor
