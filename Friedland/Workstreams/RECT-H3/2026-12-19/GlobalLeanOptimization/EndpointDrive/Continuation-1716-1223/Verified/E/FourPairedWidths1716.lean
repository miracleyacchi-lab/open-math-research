import FourContiguousBudget1405
namespace RectangularH3.Four.V24
open scoped BigOperators
noncomputable section

/-- V24 §6.18: count the final δ cells as their exact single
partial column; the J preceding full interval widths total at most
k+J−1. Each full interval is q+1 or q+2 columns in the same roster. -/
theorem paired_full_widths1716 {l q v k J δ:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l)
    (hJ:0<J) (hδ:0<δ) (hδl:δ<l) (hEq:k*l=J*(q*l+v)+δ) :
    let W:=fun i:Fin J=>intervalWidth1338 l (i.val*(q*l+v)) ((i.val+1)*(q*l+v))
    ((∑ i,W i)≤k+J-1) ∧ ∀i,W i=q+1∨W i=q+2 := by
  dsimp only
  let m:=q*l+v
  let W:=fun i:Fin J=>intervalWidth1338 l (i.val*m) ((i.val+1)*m)
  change k*l=J*m+δ at hEq
  change ((∑i,W i)≤k+J-1) ∧ ∀i,W i=q+1∨W i=q+2
  have hm:l≤m:=by
    have h:=Nat.mul_le_mul_right l (show 1≤q by omega)
    simp only [one_mul] at h
    omega
  have hm0:0<m:=hl.trans_le hm
  have hk:0<k:=by
    by_contra! h
    have hk0:k=0:=by omega
    rw [hk0,zero_mul] at hEq
    omega
  have hBefore:J*m<k*l:=by omega
  have hCover:k*l≤(J+1)*m:=by rw [Nat.add_mul,one_mul];omega
  have hs:=interval_total_width1405 (J:=J+1) hl hm0 (by omega) (by simpa using hBefore) hCover
  rw [Fin.sum_univ_castSucc] at hs
  change (∑ i:Fin J,intervalWidth1338 l (i.val*m) (min ((i.val+1)*m) (k*l)))+
    intervalWidth1338 l (J*m) (min ((J+1)*m) (k*l)) ≤ k+(J+1)-1 at hs
  have hMin(i:Fin J):min ((i.val+1)*m) (k*l)=(i.val+1)*m:=by
    apply min_eq_left
    exact (Nat.mul_le_mul_right m (show i.val+1≤J by omega)).trans hBefore.le
  simp_rw [hMin] at hs
  rw [min_eq_right hCover] at hs
  have hkMul:k*l=(k-1)*l+l:=by
    have h:=congrArg (fun z:ℕ=>z*l) (show k-1+1=k by omega)
    rw [Nat.add_mul,one_mul] at h
    exact h.symm
  have h1:k*l-1=(k-1)*l+(l-1):=by omega
  have h2:J*m=(k-1)*l+(l-δ):=by omega
  have hd1:(k*l-1)/l=k-1:=by
    rw [h1,Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt (by omega),zero_add]
  have hd2:(J*m)/l=k-1:=by
    rw [h2,Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt (by omega),zero_add]
  have hLast:intervalWidth1338 l (J*m) (k*l)=1:=by
    unfold intervalWidth1338
    rw [hd1,hd2,Nat.sub_self,zero_add]
  rw [hLast] at hs
  change (∑i,W i)+1≤k+(J+1)-1 at hs
  refine ⟨by omega,?_⟩
  intro i
  have hi:=interval_full_split_arithmetic1338 hl hq hv hvl (a:=i.val*m)
  have hb:(i.val+1)*m=i.val*m+m:=by ring
  change W i=q+1∨W i=q+2
  unfold W
  rw [hb]
  simp only [m,add_assoc] at hi ⊢
  exact hi.elim (fun h=>.inl h.2.1) (fun h=>h.elim (fun h=>.inl h.2.2.1) (fun h=>.inr h.2.2.1))

#print axioms paired_full_widths1716
end
end RectangularH3.Four.V24
