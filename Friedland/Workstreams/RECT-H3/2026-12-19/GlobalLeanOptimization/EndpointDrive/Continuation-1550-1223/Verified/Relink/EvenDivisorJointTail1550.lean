import EvenDivisorJointRaw1550
import EvenDivisorActualMarkedKernel1520
import EvenDivisorActualTail1442
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

theorem jointResidual_ordinary1550 {R m B k l q:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (w:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (F:markedResidual1520 (jointTests1550 t ζ Y w u P)) (h:Fin 2) (i:Fin m) :
    dotProduct (F.val (ζ i)) (fun r=>∑ v:Fin B,P r (h,v)*Y v i)=0 := by
  have hh:=(markedResidual_mem1520 _ F.val).mp F.property
  have h0:=congrFun hh (.inl h,i)
  change (paperRawQuotientTests1405 t ζ Y (fun j c=>w j i (.inl c)) u P*ᵥ
    formCoordinateEquiv1520 l k F.val) (.inl h,i)=0 at h0
  rw [paper_raw_ordinary_read1520] at h0
  exact h0

/-- Generic fixed prior-receiver kernel, marked residual and extra
ordinary points all refer to the same physical source variables.
No restriction is put on the target quotient by selecting the prior
receiver tests. -/
theorem generic_joint_tail1550 {R m B k l q N:ℕ}
    (p0:JointRaw1550 m l B k q→ℂ)
    (w0:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ)
    (ht0:Function.Injective (markedRawT1520 (p0∘Sum.inl)))
    (hPrior:∀ i,Function.Surjective (jointPriorRaw1550 p0 i).mulVec)
    (hw:∀ j i,(jointPriorRaw1550 p0 i).mulVec (w0 j i)=0)
    (hRank:Function.Surjective (jointMarkedRaw1550 p0 w0 u).mulVec)
    (hk:0<k) (hb:k<B) (hN:l+(k-1)/2≤m+N)
    (hBudget:k*l≤(R+2)*m+2*N) :
    Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 m l B→ℂ=>
        Generic (fun t:Fin m→ℂ=>
          Generic (fun g:(Fin q × (Fin k × (Fin 2×Fin B)))→ℂ=>
            let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
            let ζ:=normalRawZ1442 p
            let G:=fun j:Fin q=>fun r hb=>g (j,r,hb)
            Function.Injective t ∧
            (∀ i,Function.Surjective (priorTest1550 t Y G i).mulVec) ∧
            ∃ w:Fin R→Fin m→PriorCols1550 m q→ℂ,
              (∀ j i,(priorTest1550 t Y G i).mulVec (w j i)=0) ∧
              Generic (fun a:NormalRaw1442 N l B→ℂ=>
                prefixSolution1442 (markedResidual1520 (jointTests1550 t ζ Y w u (rawP1302 z)))
                  (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
                  (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
                  (normalRawZ1442 a) (normalRawY1442 a) N=⊥))))) := by
  classical
  let J:=Fin q × (Fin k × (Fin 2×Fin B))
  let cond (x:MarkedRaw1520 m l B k→ℂ) (g:J→ℂ) :Prop :=
    (∀ i,Function.Surjective (jointPriorRaw1550 (Sum.elim x g) i).mulVec) ∧
    ∃ w:Fin R→Fin m→PriorCols1550 m q→ℂ,
      (∀ j i,(jointPriorRaw1550 (Sum.elim x g) i).mulVec (w j i)=0) ∧
      Function.Surjective (jointMarkedRaw1550 (Sum.elim x g) w u).mulVec
  have hG:Generic (fun x:MarkedRaw1520 m l B k→ℂ=>Generic (cond x)):=by
    apply generic_fibre1442
    apply (generic_joint_marked1550 p0 w0 u hPrior hw hRank).mono
    intro p h
    have he:Sum.elim (p∘Sum.inl) (p∘Sum.inr)=p:=by funext a;cases a <;> rfl
    change cond (p∘Sum.inl) (p∘Sum.inr)
    simpa only [cond,he] using h
  have hG1:Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun rest:NormalRaw1442 m l B⊕Fin m→ℂ=>Generic (cond (Sum.elim z rest)))):=by
    apply generic_fibre1442
    apply hG.mono
    intro p h
    have he:Sum.elim (p∘Sum.inl) (p∘Sum.inr)=p:=by funext a;cases a <;> rfl
    rwa [he]
  have hG2:Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 m l B→ℂ=>
        Generic (fun t:Fin m→ℂ=>Generic (cond (Sum.elim z (Sum.elim p t)))))):=by
    apply hG1.mono
    intro z hz
    apply generic_fibre1442
    apply hz.mono
    intro p h
    have he:Sum.elim (p∘Sum.inl) (p∘Sum.inr)=p:=by funext a;cases a <;> rfl
    rwa [he]
  let Pair:={ij:Fin m×Fin m // ij.1≠ij.2}
  have hSlope (ij:Pair):Generic (fun t:Fin m→ℂ=>t ij.val.1≠t ij.val.2):=by
    let f:MvPolynomial (Fin m) ℂ:=X ij.val.1-X ij.val.2
    have h0:eval (markedRawT1520 (p0∘Sum.inl)) f≠0:=by
      simp only [f,map_sub,eval_X]
      exact sub_ne_zero.mpr (fun h=>ij.property (ht0 h))
    refine ⟨f,fun h=>h0 (by rw [h,map_zero]),?_⟩
    intro t ht
    exact sub_ne_zero.mp (by simpa only [f,map_sub,eval_X] using ht)
  have hTGen:Generic (fun t:Fin m→ℂ=>Function.Injective t):=
    (generic_forall hSlope).mono (fun t h i j he=>by by_contra hn;exact h ⟨(i,j),hn⟩ he)
  have hTail:=generic_even_actual_tail1442 (m:=m) (N:=N) (l:=l) hk hb hN
  apply (hG2.and hTail).mono
  intro z hz
  apply (hz.1.and hz.2).mono
  intro p hp
  apply (hp.1.and hTGen).mono
  intro t ht
  apply ht.1.mono
  intro g hg
  obtain ⟨hPrior',w,hw',hS⟩:=hg
  let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
  let ζ:=normalRawZ1442 p
  let P:=rawP1302 z
  let A:=markedResidual1520 (jointTests1550 t ζ Y w u P)
  have hS':Function.Surjective (jointTests1550 t ζ Y w u P).mulVec:=hS
  have hdim:=markedResidual_dim1520 _ hS'
  have hA:Module.finrank ℂ A≤2*N:=by
    change Module.finrank ℂ A+Fintype.card (PaperTestRows1405 R m)=k*l at hdim
    simp [PaperTestRows1405,Fintype.card_prod,Fintype.card_sum] at hdim
    rw [Nat.add_comm 2 R] at hdim
    omega
  have hOrd : ∀ (F:A) i,dotProduct (F.val (ζ i)) (evenPencilBlock1442 P 0*ᵥnormalRawY1442 p i)=0 ∧
      dotProduct (F.val (ζ i)) (evenPencilBlock1442 P 1*ᵥnormalRawY1442 p i)=0 := by
    intro F i
    exact ⟨jointResidual_ordinary1550 t ζ Y w u P F 0 i,
      jointResidual_ordinary1550 t ζ Y w u P F 1 i⟩
  exact ⟨ht.2,hPrior',w,hw',hp.2 A hA hOrd⟩

#print axioms jointResidual_ordinary1550
#print axioms generic_joint_tail1550
end
end RectangularH3.EvenDivisor
