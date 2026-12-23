import EvenDivisorReservedMoment1550
import EvenDivisorFilledWholeFrame1550
import EvenDivisorReindexMatrix1550
import EvenDivisorJointRawInj1550
import EvenDivisorPriorWitness1550
import EvenDivisorJointRaw1550
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Literal witness for §6.158–159 in the nonaligned underfill branch.
The q₀ previously killed partners use exactly q₀*s reserved marks.
The remaining R weights on the same original source lie in their
joint compensated kernel and keep the actual selected row rank. -/
theorem joint_filled_whole_source1550 {l q v s R q₀:ℕ}
    (hl:0<l) (hq:0<q) (hvl:v<l) (hR:0<R) (hk:R+2≤s+2)
    (hm:q*l+v=(s+2)+2*(R+q₀*s)) (hCap:s+2≤q*(R+2)) :
    let B:=(s+2)+R+q₀*s
    let m:=q*l+v
    ∃ (p0:JointRaw1550 m l B (s+2) q₀→ℂ)
      (w0:Fin R→Fin m→PriorCols1550 m q₀→ℂ) (u:ℕ),
      Function.Injective (markedRawT1520 (p0∘Sum.inl)) ∧
      (∀ i,Function.Surjective (jointPriorRaw1550 p0 i).mulVec) ∧
      (∀ j i,(jointPriorRaw1550 p0 i).mulVec (w0 j i)=0) ∧
      Function.Injective (jointMarkedRaw1550 p0 w0 u).mulVec := by
  classical
  dsimp only
  let f:=q₀*s
  let k:=s+2
  let B:=k+R+f
  let m:=q*l+v
  obtain ⟨e,W,hE,he,t,ζ,ht,ht0,hζ,Y,w,P,u,hY,hYread,hw,hMom,hRank⟩:=
    filled_whole_partner_frame1550 (k:=k) (f:=f) hl hq hvl hR hk hm hCap
  let T:=PaperRows1405 e (R+f) (reservedWidths1520 W f)
  have hCard:Fintype.card T=B:=by
    simp only [T,PaperRows1405,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    rw [reservedWidths_sum1520 W f]
    unfold B
    omega
  let re:T≃Fin B:=Fintype.equivFinOfCardEq hCard
  let pM:MarkedRaw1520 m l B k→ℂ :=
    Sum.elim (fun a=>P a.1 (a.2.1,re.symm a.2.2))
      (Sum.elim (Sum.elim (fun a=>ζ a.1 a.2) (fun a=>Y (re.symm a.2) a.1)) t)
  let Y₀:=markedRawY1520 pM
  let idR:Fin e:=⟨0,by omega⟩
  let i₀:=re (.inl idR)
  let fi:Fin q₀×Fin s≃Fin f:=finProdFinEquiv
  let ρ:Fin q₀×Fin s↪Fin B:=(fi.toEmbedding.trans (reservedRow1550 (e:=e) W)).trans re.toEmbedding
  let G:=priorSpecial1550 ρ i₀
  let p0:JointRaw1550 m l B k q₀→ℂ:=Sum.elim pM (fun a=>G a.1 a.2.1 a.2.2)
  let w0:Fin R→Fin m→PriorCols1550 m q₀→ℂ:=
    fun j _=>Sum.elim (w (Fin.castAdd f j)) (fun _=>0)
  have hpM:p0∘Sum.inl=pM:=rfl
  have hG:jointG1550 p0=G:=rfl
  have htM:Function.Injective (markedRawT1520 pM):=ht
  have hYM:Function.Surjective Y₀.mulVec:=by
    intro y
    obtain ⟨v,hv⟩:=hY (y∘re)
    refine ⟨v,?_⟩
    funext b
    change (Y.mulVec v) (re.symm b)=y b
    rw [hv,Function.comp_apply,re.apply_symm_apply]
  have hwM:∀j,Y₀.mulVec (w j)=0:=by
    intro j
    funext b
    change (Y.mulVec (w j)) (re.symm b)=0
    rw [hw j];rfl
  have hM:paperRawQuotientTests1405 (markedRawT1520 pM) (markedRawZ1520 pM) Y₀ w u (markedRawP1520 pM)=paperRawQuotientTests1405 t ζ Y w u P:=
    marked_reindex_matrix1550 re t ζ Y w u P
  have hm0:0<m:=by dsimp [m];omega
  obtain ⟨hRes,hAct,hZero⟩:=reserved_first_moment1550 W he t Y w hm0 hw hMom
  have hY0 (i:Fin m):Y₀ i₀ i=1:=by
    change Y (re.symm (re (.inl idR))) i=1
    rw [re.symm_apply_apply,hYread]
    change paperP1302 t 0 (t i)=1
    rw [paperP_zero1302]
  have hsep (g:Fin q₀)(j:Fin s):ρ (g,j)≠i₀:=by
    intro h
    have hh:=re.injective (show re (reservedRow1550 W (fi (g,j)))=re (.inl idR) from h)
    change Sum.inr _=Sum.inl _ at hh
    cases hh
  have hRead (x:Fin m→ℂ)(b:Fin B):(Y₀.mulVec x) b=(Y.mulVec x) (re.symm b):=rfl
  have hD (gj:Fin q₀×Fin s):Y₀.mulVec (fun i=>t i*w (Fin.natAdd R (fi gj)) i)=
      fun b=>if b=ρ gj then 1 else 0 := by
    funext b
    rw [hRead]
    have hh:=congrFun (hRes (fi gj)) (re.symm b)
    rw [hh]
    have heq:re.symm b=reservedRow1550 W (fi gj) ↔ b=ρ gj := by
      change re.symm b=reservedRow1550 W (fi gj) ↔ b=re (reservedRow1550 W (fi gj))
      exact re.symm_apply_eq
    by_cases hx:b=ρ gj
    · rw [if_pos (heq.mpr hx),if_pos hx]
    · rw [if_neg (fun hh=>hx (heq.mp hh)),if_neg hx]
  have hZ (j:Fin R): (Y₀.mulVec (fun i=>t i*w (Fin.castAdd f j) i)) i₀=0:=by
    rw [hRead]
    change (Y.mulVec _) (re.symm (re (.inl idR)))=0
    rw [re.symm_apply_apply]
    exact hZero _
  have hρ (j:Fin R)(gj:Fin q₀×Fin s):
      (Y₀.mulVec (fun i=>t i*w (Fin.castAdd f j) i)) (ρ gj)=0:=by
    rw [hRead]
    change (Y.mulVec _) (re.symm (re (reservedRow1550 W (fi gj))))=0
    rw [re.symm_apply_apply]
    exact hAct _ _
  refine ⟨p0,w0,u,htM,?_,?_,?_⟩
  · intro i
    unfold jointPriorRaw1550
    rw [hpM,hG]
    exact prior_special_surj1550 t Y₀ ρ i₀ hsep hYM hY0
      (fun gj=>w (Fin.natAdd R (fi gj))) (fun gj=>hwM _) hD i
  · intro j i
    unfold jointPriorRaw1550
    rw [hpM,hG]
    exact prior_special_kernel1550 t Y₀ ρ i₀ (w (Fin.castAdd f j))
      (hwM _) (hρ j) (hZ j) i
  · have hEq : jointMarkedRaw1550 p0 w0 u = (paperRawQuotientTests1405
        (markedRawT1520 pM) (markedRawZ1520 pM) Y₀ w u (markedRawP1520 pM)).submatrix
        (activeTestRows1520 R f m) id := by
      ext row rx
      rcases row with ⟨h|j,i⟩ <;> rfl
    rw [hEq,hM]
    exact hRank
#print axioms joint_filled_whole_source1550
end
end RectangularH3.EvenDivisor
