import Close731
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 110000
variable {a b e j d p H : ℕ}

/-- Constant scalar quota, with no upper bound on the quota independent of j.
    Keep H rows free in each column for the omitted positions. -/
theorem flat732 (hj:0<j) (hb:0<b) (ka:j+1<a) (pj:p≤j) (cost:j*j≤(b-1)*p)
    (hd:(e+j)/b+1=d) (up:j+1≤d) (lim:d≤a-1)
    (enough:(b-1)*(d-(j+1)+p)+(d-j+(d-(j+1)+p)-1)*H<(a-(j+1))*H)
    (fund:d*(j-((e+(j+1)-d-(b-1)*j)/(a-(j+1))))+j+H≤b-1) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  let m:=a-(j+1)
  let n:=b-1
  let u:=d-(j+1)+p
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
  obtain ⟨V,hv,bal⟩:=balance (m:=m) s (fun i=>q i-j) (fun i _=>by have :=height i;omega)
  have vs : ∑ t,load s V t=N:=(total s V).trans ((sum_congr rfl hv).trans qv)
  have vv (t): N/m ≤ load s V t:= (tight bal (z:=N/m)
    (by rw [vs];exact Nat.mul_div_le _ _) (by rw [vs,Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)) t).1
  let w:=d-j+u-1
  obtain ⟨O,ho,cap⟩:=avoid (v:=w) (H:=H) s V (fun _=>u) (fun _=>H)
    (fun _=>le_rfl) (fun i hi=>by rw [hv i hi];have :=height i;omega)
    (by rw [sum_const,sc,sum_const,card_fin,smul_eq_mul,smul_eq_mul];exact enough)
  let U:Mat b m:=fun i=>(V i ∪ O i)ᶜ
  let P:Fin b→ℕ:=fun i=>if i=ell then 0 else p
  have pe:P ell=0:=by simp [P]
  refine ⟨P,Function.update U ell ∅,Function.update V ell ∅,pe,by simp,by simp,?_,?_,?_⟩
  · rw [←sum_erase_add _ _ (mem_univ ell),pe,Nat.add_zero]
    have t : (∑ i∈s,P i)=n*p:=by
      rw [sum_congr rfl (show ∀i∈s,P i=p from fun i hi=>if_neg (mem_erase.mp hi).1),sum_const,sc,smul_eq_mul]
    exact cost.trans t.ge
  · intro t
    rw [eraseLoad,eraseLoad]
    change q ell*(j-load s V t)≤load s U t
    by_cases vc:j≤load s V t
    · rw [Nat.sub_eq_zero_of_le vc,Nat.mul_zero];omega
    have z:=minusLoad s V O t (fun i hi=>(ho i hi).2)
    change load s U t+_+_=s.card at z
    have ct:load s O t≤H:=cap t
    have nk : (e+(j+1)-d-(b-1)*j)/(a-(j+1))≤N/m:=
      Nat.div_le_div_right (by have :=height ell;unfold N n;omega)
    have tt:=Nat.mul_le_mul (height ell).2 (Nat.sub_le_sub_left (nk.trans (vv t)) j)
    omega
  intro i hi
  rw [Function.update_of_ne hi,Function.update_of_ne hi,show P i=p by exact if_neg hi]
  have si:i∈s:=mem_erase.mpr ⟨hi,mem_univ _⟩
  obtain ⟨eq,dis⟩:=ho i si
  have full : (U i).card+(V i).card+(O i).card=m:=by
    have k:=card_union_of_disjoint dis.symm
    have l:=card_le_univ (V i ∪ O i)
    rw [Fintype.card_fin] at l
    unfold U;rw [card_compl,Fintype.card_fin];omega
  have v:=hv i si
  have qi:=height i
  have ql:=height ell
  refine ⟨disjoint_left.mpr (fun t e w=>mem_compl.mp e (mem_union.mpr (.inl w))),by omega,pj,by omega,by omega,?_⟩
  rw [show j+1+(V i).card-q i=1 by omega,Nat.one_mul];omega
#print axioms flat732
end RectangularH3.Upper.Move
