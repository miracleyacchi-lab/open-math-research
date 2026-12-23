import EvenDivisorMarkedKernel1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- The §6.158 l≥m case: in the exact residual kernel (earlier selected
marks zero), the remaining-mark coordinates and the two ordinary rows
are independent at each original point. The beta marks are disjoint from
all earlier marks; no extra copy of ker Y is taken. -/
theorem remaining_partner_surj1302 {k D q s r0 : ℕ} (hk : 0<k)
    (α : Fin q × Fin s ↪ Fin D) (β : Fin r0 ↪ Fin D)
    (hsep : ∀ g j h,α (g,j)≠β h)
    (t : Fin (k+2*D)→ℂ)
    (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
    (w : Fin D→Fin (k+2*D)→ℂ)
    (h0 : ∀ i,Y ⟨0,by omega⟩ i=1)
    (hw : ∀ j,Y.mulVec (w j)=0)
    (hd : ∀ j,Y.mulVec (fun i=>t i*w j i)=
        fun i=>if i=predecessor1302 k D j then 1 else 0)
    (i : Fin (k+2*D)) (target : Fin r0 ⊕ Fin 2→ℂ) :
    ∃ (v : Fin (k+2*D)→ℂ) (c1 c2 : ℂ),
      Y.mulVec v=0 ∧
      (∀ g j,Y.mulVec (fun l=>t l*v l)
        (predecessor1302 k D (α (g,j)))=0) ∧
      (∀ h,Y.mulVec (fun l=>t l*v l) (predecessor1302 k D (β h))+
        c1*Y (predecessor1302 k D (β h)) i=target (.inl h)) ∧
      Y.mulVec (fun l=>t l*v l) ⟨0,by omega⟩+c1*Y ⟨0,by omega⟩ i=target (.inr 0) ∧
      c2*Y ⟨0,by omega⟩ i=target (.inr 1) := by
  classical
  let c1 := target (.inr 0)
  let c2 := target (.inr 1)
  let req : Fin r0→ℂ := fun h=>target (.inl h)-c1*Y (predecessor1302 k D (β h)) i
  let coeff : Fin D→ℂ := Function.extend β req (fun _=>0)
  have hc (h : Fin r0) : coeff (β h)=req h := β.injective.extend_apply _ _ _
  have hac (g : Fin q) (j : Fin s) : coeff (α (g,j))=0 := by
    apply Function.extend_apply'
    rintro ⟨h,hh⟩
    exact hsep g j h hh.symm
  let v : Fin (k+2*D)→ℂ := ∑ j : Fin D, coeff j • w j
  have hv : Y.mulVec v=0 := by
    change Y.mulVecLin v=0
    unfold v
    rw [map_sum]
    simp [map_smul,hw]
  have hscale : (fun l=>t l*v l)=
      ∑ j : Fin D, coeff j • (fun l=>t l*w j l) := by
    funext l
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hvd : Y.mulVec (fun l=>t l*v l)=
      ∑ j : Fin D, coeff j • (fun b : Fin (k+D)=>
        if b=predecessor1302 k D j then (1:ℂ) else 0) := by
    rw [hscale]
    change Y.mulVecLin _=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    exact congrArg (coeff j • ·) (hd j)
  have hpred (j : Fin D) :
      Y.mulVec (fun l=>t l*v l) (predecessor1302 k D j)=coeff j := by
    rw [hvd]
    simp [Finset.sum_apply,Pi.smul_apply,(predecessor_injective1302 k D).eq_iff]
  have hzero : Y.mulVec (fun l=>t l*v l) ⟨0,by omega⟩=0 := by
    rw [hvd]
    have hn (j : Fin D) : (⟨0,by omega⟩ : Fin (k+D)) ≠ predecessor1302 k D j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [predecessor1302] at hh
      omega
    simp [Finset.sum_apply,Pi.smul_apply,hn]
  refine ⟨v,c1,c2,hv,?_,?_,?_,?_⟩
  · intro g j
    rw [hpred,hac]
  · intro h
    rw [hpred,hc]
    dsimp [req]
    ring
  · simp [hzero,h0,c1]
  · simp [h0,c2]

#print axioms remaining_partner_surj1302
end RectangularH3.EvenDivisor
