import Split723
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 90000
variable {b m A n D : ℕ}

/-- D rows take one more V cell. All 81 scalar positions are placed
    in the other rows. Each selected row costs 19 omissions. -/
theorem slots724 (s:Finset (Fin b)) (sc:s.card=n) (q:Fin b→ℕ)
    (bounds:∀i,14≤q i ∧ q i≤15)
    (hm:38≤m) (ha:5≤A) (lower:41+D≤n) (upper:n≤81)
    (few:19*D≤5*m) (budget:81+5*n+14*D≤m*A)
    (price:12*A+(A+6)*7+19*D<m*A+(A-1)) (balanceV:(∑i∈s,(q i-9))+D=7*m) :
    ∃ (p:Fin b→ℕ) (V O:Mat b m), (∀i,i∉s→p i=0) ∧ (∑i∈s,p i)=81 ∧
      (∀t,load s V t=7 ∧ load s O t≤A) ∧ ∀i∈s,Disjoint (O i) (V i) ∧
        p i≤2 ∧ (((V i).card=q i-9 ∧ (O i).card=p i+5) ∨
          ((V i).card=q i-9+1 ∧ (O i).card=19 ∧ p i=0)) := by
  obtain ⟨B,bs,sz⟩:=pick (s:=s) (k:=D) (by omega)
  let T:=s \ B
  have tn : T.card=n-D:=by unfold T;rw [card_sdiff_of_subset bs,sz,sc]
  obtain ⟨P,pt,pc⟩:=pick (s:=T) (k:=81-(n-D)) (by omega)
  have ps : P⊆s:=pt.trans sdiff_subset
  let p:Fin b→ℕ:=fun i=>(if i∈T then 1 else 0)+(if i∈P then 1 else 0)
  have pay : ∑i∈s,p i=81:=by
    have tv : s.filter (fun i=>i∈T)=T:=by ext i;simp [T]
    have pv : s.filter (fun i=>i∈P)=P:=by ext i;simp only [mem_filter,and_iff_right_iff_imp];exact fun h=>ps h
    unfold p;rw [sum_add_distrib,←card_filter,←card_filter,tv,pv,tn,pc];omega
  have po (i) (hi:i∉T):p i=0:=by simp [p,hi,show i∉P from fun u=>hi (pt u)]
  let x:Fin b→ℕ:=fun i=>if i∈B then 1 else 0
  let h:Fin b→ℕ:=fun i=>19*x i
  let f:Fin b→ℕ:=fun i=>q i-9+x i
  let g:Fin b→ℕ:=fun i=>5*(1-x i)+p i
  have prop (i) (hi:i∈s) : (x i=1 ∧ p i=0) ∨ (x i=0 ∧ 1≤p i ∧ p i≤2):=by
    by_cases w:i∈B
    · exact .inl ⟨if_pos w,po i (by simp [T,w])⟩
    have it:i∈T:=mem_sdiff.mpr ⟨hi,w⟩
    right;refine ⟨if_neg w,?_⟩
    unfold p;rw [if_pos it];split <;> omega
  have xt : ∑i∈s,x i=D:=by
    have v : s.filter (fun i=>i∈B)=B:=by ext i;simp only [mem_filter,and_iff_right_iff_imp];exact fun u=>bs u
    unfold x;rw [←card_filter,v,sz]
  have ht : ∑i∈s,h i=19*D:=by unfold h;rw [←mul_sum,xt]
  have gt : (∑i∈s,g i)+5*D=5*n+81:=by
    have u:(∑i∈s,(1-x i))+(∑i∈s,x i)=n:=by
      rw [←sum_add_distrib,sum_congr rfl (show ∀i∈s,1-x i+x i=1 from fun i hi=>by have :=prop i hi;omega),
        sum_const,sc,smul_eq_mul,Nat.mul_one]
    unfold g;rw [sum_add_distrib,←mul_sum,pay];omega
  have rows (i) (hi:i∈s) : h i≤19 ∧ f i≤7 ∧ g i≤7 ∧ f i+g i≤13 ∧ (h i=0 ∨ g i=0):=by
    have :=bounds i
    have u:=prop i hi
    unfold h f g;omega
  obtain ⟨V,O,row,col⟩:=split723 hm ha s h f g rows (by omega)
    (by unfold f;rw [sum_add_distrib,xt,balanceV]) (by omega) (by omega)
  refine ⟨p,V,O,fun i hi=>po i (fun u=>hi (mem_sdiff.mp u).1),pay,col,?_⟩
  intro i hi
  obtain ⟨vf,og,dis⟩:=row i hi
  refine ⟨dis,?_⟩
  rw [vf,og];unfold f h g
  have :=prop i hi
  omega
#print axioms slots724
end RectangularH3.Upper.Move
