import Plan629
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
variable {a b m n j d E : ℕ}

def fuel (a b E j : ℕ) : Prop :=
  let d:=(E+j)/b+1
  let n:=b-1
  let m:=a-(j+1)
  let x:=j*j-n
  let fee:=n*(d-j)+x
  let w:=d-j+(d-j+1)-1
  2≤j ∧ j+1<a ∧ a≤b ∧ j+1≤d ∧ d+2≤a ∧ x≤n ∧
    good m n j d w (E+(j+1)-d-n*j) fee ∧ good m n j d w (E+(j+1)-(d-1)-n*j) fee
instance decFuel (a b E j : ℕ) : Decidable (fuel a b E j) := by
  unfold fuel;dsimp only;infer_instance

theorem heights (b E j : ℕ) (hb : 0<b) :
    let d:=(E+j)/b+1
    ∃ q:Fin b → ℕ, (∑ i,q i)=E+(j+1) ∧ ∀ i, q i=d ∨ q i=d-1 := by
  intro d
  obtain ⟨A,_,hA⟩:=pick (s:=(univ : Finset (Fin b))) (k:=(E+j)%b+1) (by rw [card_fin];exact Nat.mod_lt _ hb)
  refine ⟨fun i=>(E+j)/b+if i∈A then 1 else 0,?_,?_⟩
  · rw [sum_add_distrib,sum_const,card_fin,smul_eq_mul,←card_filter,
      show univ.filter (fun i=>i∈A)=A by ext;simp,hA]
    have :=Nat.div_add_mod (E+j) b
    omega
  intro i;unfold d;dsimp only;split
  · exact .inl rfl
  · exact .inr (by simp)

theorem spend (h : fuel a b E j) :
    ∃ q:Fin b → ℕ, (∑ i,q i)=E+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q := by
  let d:=(E+j)/b+1
  let n:=b-1
  let x:=j*j-n
  obtain ⟨hj,ka,ab,hd,up,xb,c,d'⟩:=h
  change j+1≤d at hd
  change d+2≤a at up
  obtain ⟨q,qt,height⟩:=heights b E j (by omega)
  have H (i : Fin b) : j≤q i ∧ q i≤d:=by
    have v:q i=d ∨ q i=d-1:=height i
    omega
  refine ⟨q,qt,fun i=>by have :=H i;omega,?_⟩
  intro ell
  let s:Finset (Fin b):=univ.erase ell
  have sc : s.card=n:=by unfold s n;rw [card_erase_of_mem (mem_univ _),card_fin]
  obtain ⟨A,sub,sz⟩:=pick (s:=s) (k:=x) (by rw [sc];exact xb)
  let p:=fun i=> if i=ell then 0 else 1+if i∈A then 1 else 0
  have pe : p ell=0:=by simp [p]
  have bp : ∀ i,i≠ell → 1≤p i ∧ p i≤2:=by
    intro i h;unfold p;rw [if_neg h];split <;> omega
  have ps : ∑ i∈s,p i=n+x:=by
    have e: ∑ i∈s,p i=∑ i∈s,(1+if i∈A then 1 else 0 : ℕ):=
      sum_congr rfl (fun i hi=>if_neg (mem_erase.mp hi).1)
    rw [e,sum_add_distrib,sum_const,sc,smul_eq_mul,←card_filter,show s.filter (fun i=>i∈A)=A by
      ext i;simp only [mem_filter,and_iff_right_iff_imp];exact fun h=>sub h,sz,Nat.mul_one]
  refine build hj ka hd up H pe bp ?_ ?_
  · rw [←sum_erase_add _ _ (mem_univ ell),pe,ps];unfold x;omega
  have qv : ∑ i∈s,(q i-j)=E+(j+1)-q ell-n*j:=by
    have e : ∑ i∈s,(q i-j+j)=∑ i∈s,q i:=sum_congr rfl (fun i _=>Nat.sub_add_cancel (H i).1)
    rw [sum_add_distrib,sum_const,sc,smul_eq_mul] at e
    have v : (∑ i∈s,q i)+q ell=E+(j+1):=(sum_erase_add _ _ (mem_univ ell)).trans qt
    omega
  have pv : ∑ i∈s,(d-j-1+p i)=n*(d-j)+x:=by
    rw [sum_add_distrib,sum_const,sc,smul_eq_mul,ps]
    have v : n*(d-j)=n*(d-j-1)+n:=by
      conv => lhs;rw [show d-j=d-j-1+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  rw [qv,pv]
  rcases height ell with k|k
  · rw [k];exact c
  rw [k];exact d'
#print axioms spend
end RectangularH3.Upper.Move
