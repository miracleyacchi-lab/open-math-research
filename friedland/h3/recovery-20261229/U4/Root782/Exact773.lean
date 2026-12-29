import Range772
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b e j d : ℕ}

theorem exact773 (hj:10≤j) (ha:3*(j-2)<a) (ab:a≤b)
    (hd:(e+j)/b+1=d) (dl:j-1≤d) (du:d≤j)
    (cost:j*j≤b-1) (fee:j*j+(b-1)*(j-2)≤e)
    (fund:(a-(j+1))*(d*j)+j*j+(b*j-e)*(d-2)≤(b-1)*(a-(j+1))) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(j+1) ∧ (∀i,0<q i) ∧ Plan a b j q := by
  let m:=a-(j+1)
  let n:=b-1
  have mo:0<m:=by unfold m;omega
  obtain ⟨q,qt,heights⟩:=heights b e j (by omega)
  rw [hd] at heights
  have height (i:Fin b) : j-2≤q i ∧ q i≤j:=by have :=heights i;omega
  refine ⟨q,qt,fun i=>by have :=height i;omega,?_⟩
  intro ell
  let S:=univ.erase ell
  have sc : S.card=n:=by unfold S n;rw [card_erase_of_mem (mem_univ _),card_fin]
  have hv : (∑ i∈S,q i)+q ell=e+(j+1):=(sum_erase_add _ _ (mem_univ ell)).trans qt
  let R:=S.filter (fun i=>j-1≤q i)
  have num:j*j≤R.card:=by
    by_cases h:d=j
    · have z:R=S:=filter_true_of_mem (fun i _=>by have :=heights i;omega)
      rwa [z,sc]
    have v:(∑ i∈S,q i)≤∑ i∈S,((if j-1≤q i then 1 else 0)+(j-2)):=by
      apply sum_le_sum
      intro i _
      have t:=heights i
      split <;> omega
    rw [sum_add_distrib,←card_filter,sum_const,sc,smul_eq_mul] at v
    change j*j+n*(j-2)≤e at fee
    change _≤R.card+n*(j-2) at v
    have :=height ell
    omega
  obtain ⟨T,_,ts,tc⟩:=exists_subsuperset_card_eq (empty_subset R) (by simp : (∅:Finset (Fin b)).card≤j*j) num
  let p:=fun i=>if i∈T then 1 else 0
  have pv:(∑ i∈S,p i)=j*j:=by
    have eq:S.filter (fun i=>i∈T)=T:=by
      ext i
      exact mem_filter.trans ⟨And.right,fun v=>⟨(mem_filter.mp (ts v)).1,v⟩⟩
    unfold p
    rw [←card_filter,eq,tc]
  let f:=fun i=>m-(p i+(j-q i)*(d-2))
  have hu : m*(d*j)≤∑ i∈S,f i:=by
    have u : (∑ i∈S,(j-q i))+(∑ i∈S,q i)=n*j:=by
      rw [←sum_add_distrib]
      calc
        _ = ∑ _i∈S,j:=sum_congr rfl (fun i _=>Nat.sub_add_cancel (height i).2)
        _ = _:=by rw [sum_const,sc,smul_eq_mul]
    have g:(∑ i∈S,(j-q i))≤b*j-e:=by
      have t:=height ell
      have nn:n*j+j=b*j:=by rw [←Nat.succ_mul,show n.succ=b by unfold n;omega]
      omega
    have lo: (∑ _i∈S,m)≤∑ i∈S,(f i+p i+(j-q i)*(d-2)) :=by
      exact sum_le_sum (fun i _=>by unfold f;omega)
    rw [sum_const,sc,smul_eq_mul,sum_add_distrib,sum_add_distrib,pv,←sum_mul] at lo
    have v:=Nat.mul_le_mul_right (d-2) g
    change m*(d*j)+j*j+(b*j-e)*(d-2)≤n*m at fund
    omega
  obtain ⟨U,eq,bal⟩:=balance (m:=m) S f (fun i _=>Nat.sub_le _ _)
  have vs: ∑ t,load S U t=∑ i∈S,f i:=(total S U).trans (sum_congr rfl eq)
  let P:=Function.update p ell 0
  refine ⟨P,Function.update U ell ∅,fun _=>∅,by simp [P],by simp,rfl,?_,?_,?_⟩
  · rw [←sum_erase_add _ _ (mem_univ ell),show P ell=0 by simp [P],Nat.add_zero]
    change j*j≤∑ i∈S,P i
    rw [show (∑ i∈S,P i)=∑ i∈S,p i from sum_congr rfl
      (fun i h=>Function.update_of_ne (mem_erase.mp h).1 _ _)]
    exact pv.ge
  · intro t
    rw [eraseLoad]
    have x:=Nat.mul_le_mul (show q ell≤d by have :=heights ell;omega) (show j-(univ.filter (fun _i:Fin b=>t∈(∅:Finset (Fin m)))).card≤j by omega)
    refine x.trans ?_
    let N:=∑ i∈S,f i
    have lf:=tight bal (z:=N/m) (by rw [vs];exact Nat.mul_div_le _ _) (by
      rw [vs,Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul mo).mp (Nat.lt_succ_self _)) t
    exact le_trans ((Nat.le_div_iff_mul_le mo).mpr (by rw [Nat.mul_comm];exact hu)) lf.1
  intro i h
  rw [show P i=p i from Function.update_of_ne h _ _,Function.update_of_ne h _ _,eq i (mem_erase.mpr ⟨h,mem_univ _⟩)]
  have hi:=height i
  have he:=height ell
  have pp:p i≤1:=by unfold p;split <;> omega
  have exacta:m+(j+1)=a:=by unfold m;omega
  have fl:f i≤m-p i:=by unfold f;omega
  have el:q ell≤d:=by have :=heights ell;omega
  have ci:q i≤d:=by have :=heights i;omega
  simp only [card_empty,Nat.add_zero,disjoint_empty_right,true_and]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  by_cases z:f i=0
  · rw [z]
    by_cases lo:j-1≤q i
    · have u:=Nat.mul_le_mul (show j+1-q i≤2 by omega) (show q ell-1≤j-1 by omega)
      omega
    have u:=Nat.mul_le_mul (show j+1-q i≤3 by omega) (show q ell-1≤j-2 by have :=heights ell;have :=heights i;omega)
    have co:i∉T:=fun w=>lo (mem_filter.mp (ts w)).2
    rw [show p i=0 from if_neg co]
    omega
  have r:=Nat.mul_le_mul_left (j+1-q i) (show q ell-1≤d-1 by omega)
  have v:(j+1-q i)*(d-1)=(j-q i)*(d-1)+(d-1):=by
    rw [show j+1-q i=j-q i+1 by omega,Nat.add_mul,one_mul]
  have z1:(j-q i)*(d-1)=(j-q i)*(d-2)+(j-q i):=by
    rw [show d-1=d-2+1 by omega,Nat.mul_add,mul_one]
  have small:=heights i
  unfold f at *
  omega
#print axioms exact773
end RectangularH3.Upper.Move
