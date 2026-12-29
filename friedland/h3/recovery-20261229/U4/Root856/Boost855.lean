import Equal791
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 110000
variable {a b e j d p H : ℕ}

/-- Balance both arrays after adding one full direction in D columns.
Each additional direction costs d-1 omitted positions. This lets the
minimum full load increase even when its old average was nonintegral. -/
theorem boost855 {D z : ℕ} (hj:0<j) (hb:0<b) (ka:j+1<a) (pj:p+1≤j) (cost:j*j≤(b-1)*p)
    (hd:(e+j)/b+1=d) (up:j+1≤d) (pickD:D≤b-1)
    (fit:d-j+1+(d-(j+1)+p+(d-1))≤a-(j+1))
    (enough:(b-1)*(d-(j+1))+j*j+(d-1)*D≤(a-(j+1))*H)
    (target:z*(a-(j+1))≤e+(j+1)-d-(b-1)*j+D)
    (fund:(d-1)*(j-z)+j+H≤b-1) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  let m:=a-(j+1)
  let n:=b-1
  have hm:0<m:=by omega
  obtain ⟨q,qt,heights⟩:=heights b e j hb
  rw [hd] at heights
  have height (i:Fin b) : j≤q i ∧ q i≤d:=by have :=heights i;omega
  refine ⟨q,qt,fun i=>hj.trans_le (height i).1,?_⟩
  intro ell
  let s:=univ.erase ell
  have sc : s.card=n:=by unfold s n;rw [card_erase_of_mem (mem_univ _),card_fin]
  let N:=e+(j+1)-q ell-n*j
  have qv : ∑ i∈s,(q i-j)=N:=by
    have h : (∑ i∈s,(q i-j+j))=∑ i∈s,q i:=sum_congr rfl (fun i _=>Nat.sub_add_cancel (height i).1)
    rw [sum_add_distrib,sum_const,sc,smul_eq_mul] at h
    have v : (∑ i∈s,q i)+q ell=e+(j+1):=(sum_erase_add _ _ (mem_univ ell)).trans qt
    unfold N;omega
  obtain ⟨f,fp,sum⟩:=scalar791 s p (j*j) (by rw [sc];exact cost)
  obtain ⟨x,hx,xs⟩:=scalar791 s 1 D (by rw [sc,mul_one];exact pickD)
  obtain ⟨V,O,hv,ho,bal,cap⟩:=equal791 (m:=m) (H:=H) s (fun i=>q i-j+x i)
    (fun i=>d-(j+1)+f i+(d-1)*x i)
    (fun i _=>by
      have y:=height i
      have g:=fp i
      have u:=Nat.mul_le_mul_left (d-1) (hx i)
      rw [mul_one] at u
      have v:=hx i
      unfold m;omega)
    (by rw [sum_add_distrib,sum_add_distrib,sum,sum_const,sc,smul_eq_mul,←Finset.mul_sum,xs];exact enough)
  have vs : ∑ t,load s V t=N+D:=by
    rw [total,sum_congr rfl hv,sum_add_distrib,qv,xs]
  have vv (t): (N+D)/m ≤ load s V t:= (tight bal (z:=(N+D)/m)
    (by rw [vs];exact Nat.mul_div_le _ _) (by rw [vs,Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)) t).1
  let U:Mat b m:=fun i=>(V i ∪ O i)ᶜ
  let P:Fin b→ℕ:=fun i=>if i=ell then 0 else f i
  have pe:P ell=0:=by simp [P]
  refine ⟨P,Function.update U ell ∅,Function.update V ell ∅,pe,by simp,by simp,?_,?_,?_⟩
  · rw [←sum_erase_add _ _ (mem_univ ell),pe,Nat.add_zero]
    rw [sum_congr rfl (show ∀i∈s,P i=f i from fun i hi=>if_neg (mem_erase.mp hi).1),sum]
  · intro t
    rw [eraseLoad,eraseLoad]
    change q ell*(j-load s V t)≤load s U t
    by_cases vc:j≤load s V t
    · rw [Nat.sub_eq_zero_of_le vc,Nat.mul_zero];omega
    have zl:=minusLoad s V O t (fun i hi=>(ho i hi).2)
    change load s U t+_+_=s.card at zl
    have ct:load s O t≤H:=cap t
    have nk : z≤(N+D)/m:= (Nat.le_div_iff_mul_le hm).mpr
      (by have :=height ell;unfold N n m;omega)
    have tt:=Nat.mul_le_mul (height ell).2 (Nat.sub_le_sub_left (nk.trans (vv t)) j)
    have bill:=Nat.mul_le_mul_left (d-1) (Nat.sub_le_sub_left (nk.trans (vv t)) j)
    have paid:=Nat.mul_le_mul_right (j-load s V t) (height ell).2
    rw [Nat.sub_mul,one_mul] at bill
    omega
  intro i hi
  rw [Function.update_of_ne hi,Function.update_of_ne hi,show P i=f i by exact if_neg hi]
  have si:i∈s:=mem_erase.mpr ⟨hi,mem_univ _⟩
  obtain ⟨eq,dis⟩:=ho i si
  have full : (U i).card+(V i).card+(O i).card=m:=by
    have k:=card_union_of_disjoint dis.symm
    have l:=card_le_univ (V i ∪ O i)
    rw [Fintype.card_fin] at l
    unfold U;rw [card_compl,Fintype.card_fin];omega
  have v:=hv i si
  have fi:=fp i
  have qi:=height i
  have ql:=height ell
  have one:=hx i
  have paid : (j+1+(V i).card-q i)*(q ell-1)≤(d-1)+(d-1)*x i:=by
    rw [show j+1+(V i).card-q i=1+x i by omega,Nat.mul_comm,show d-1+(d-1)*x i=(d-1)*(1+x i) by rw [Nat.mul_add,Nat.mul_one]]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨disjoint_left.mpr (fun t e w=>mem_compl.mp e (mem_union.mpr (.inl w))),by omega,by omega,
    by omega,by omega,by omega⟩
#print axioms boost855
end RectangularH3.Upper.Move
