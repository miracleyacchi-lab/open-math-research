import Route906
import Broad905
import LocalBridge
namespace RectangularH3.Read908
open V24Central.Paired70 Distant321 Route906
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 106000
variable {a b c r z y : ℕ}

def set4 (x t u v:Fin c) : Finset (Fin c) := {x,t,u,v}
theorem weight {x t u v:Fin c}
    (h:x.val≠t.val ∧ x.val≠u.val ∧ x.val≠v.val ∧ t.val≠u.val ∧ t.val≠v.val ∧ u.val≠v.val)
    (f:Fin c→ℕ) :
    (∑ i∈set4 x t u v,f i)=f x+(f t+(f u+f v)) := by
  have xt:x≠t:=by omega
  have xu:x≠u:=by omega
  have xv:x≠v:=by omega
  have tu:t≠u:=by omega
  have tv:t≠v:=by omega
  have uv:u≠v:=by omega
  simp [set4,xt,xu,xv,tu,tv,uv]
theorem unit_count (f:ℕ→Fin c) (w n:ℕ) (q:Fin c)
    (ok:∀ j,j<n → (f j).val=atJ w j) :
    (∑ j∈(Finset.range n).filter (fun j=>f j=q),2*j)=units w q.val n := by
  rw [Finset.sum_filter]
  induction n with
  | zero => simp [units]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (fun j lt=>ok j (by omega))]
    have iff:f n=q ↔ atJ w n=q.val:=by rw [←ok n (by omega),Fin.ext_iff]
    change _=units w q.val n + if atJ w n=q.val then 2*n else 0
    simp only [iff]
theorem grid (verified:Route906.check a b c r z y=true) : GridSpan a b c r := by
  obtain ⟨⟨hc,ab⟩,rows⟩:=Route906.read verified
  have row (i:Fin c):= (rows i.val i.isLt).1
  have src (i:Fin c):= (rows i.val i.isLt).2
  let X:Fin c→Fin c:=fun i=>⟨x0 z i.val,(row i).2.2.2.1⟩
  let Y:Fin c→Fin c:=fun i=>⟨x1 z i.val,(row i).2.2.2.2.1⟩
  let U:Fin c→Fin c:=fun i=>⟨x2 z i.val,(row i).2.2.2.2.2.1⟩
  let V:Fin c→Fin c:=fun i=>⟨x3 z i.val,(row i).2.2.2.2.2.2.1⟩
  let M:Fin c→Fin c:=fun i=>⟨mate z i.val,(row i).1⟩
  let F:Fin c→ℕ:=fun i=>Route906.mark z i.val
  let K:Fin c→ℕ:=fun i=>H z i.val
  let T:Fin c→ℕ:=fun i=>Route906.net z i.val
  let R:Fin c→ℕ→Fin c:=fun i j=>if h:j<K i then ⟨atJ (box y i.val) j,(src i j h).1⟩ else i
  let D:Fin c→Finset (Fin c):=fun i=>set4 (X i) (Y i) (U i) (V i)
  have rv (i:Fin c) (j:ℕ) (lt:j<K i):(R i j).val=atJ (box y i.val) j:=by
    simp only [R,dif_pos lt]
  have mem (i q:Fin c):i∈D q ↔ hit z q.val i.val:=by
    simp only [D,set4,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,X,Y,U,V,Route906.hit]
  have wt (i:Fin c) (g:Fin c→ℕ) :
      (∑d∈D i,g d)=g (X i)+(g (Y i)+(g (U i)+g (V i))):=by
    have p:=row i
    unfold valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,v1,v2,v3,v4,v5,v6,_⟩:=p
    exact weight ⟨v1,v2,v3,v4,v5,v6⟩ g
  have priced (i:Fin c) :
      T i+r=c*K i+T (finRotate c i) ∧ 5≤K i ∧ 2*K i≤a ∧
      K i+(∑d∈D i,K d)+3≤b ∧
      (a-K i)*(b-K i)+F i≤r-K i+
        (∑ d∈D i,∑ j∈(Finset.range (K d)).filter (fun j=>R d j=i),2*j)+F (M i):=by
    have p:=row i
    unfold valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,net,lo,hi,fit,bill⟩:=p
    have eq (d:Fin c) : (∑ j∈(Finset.range (K d)).filter (fun j=>R d j=i),2*j)=give z y i.val d.val:=
      unit_count (R d) _ _ i (rv d)
    rw [wt,wt,eq,eq,eq,eq]
    have n:(finRotate c i).val=(i.val+1)%c:=(stepN i).symm
    unfold T
    rw [n]
    exact ⟨net,lo,hi,fit,bill⟩
  have total : (∑ i,K i)=r := by
    have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>(priced i).1)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp (finRotate c) T,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin,←Finset.mul_sum] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<c) (by omega)
  refine Multi904.grid ⟨K,R,D,X,F,fun i=>by unfold F Route906.mark;omega,M,
    fun i=>Fin.ext (row i).2.1,fun i=>(row i).2.2.1,?_,?_,?_,?_,hc,total,fun i=>(priced i).2.1,
    fun i=>(priced i).2.2.2.1,fun i j=>by have:=(priced i).2.2.1; have:=(priced j).2.2.1;omega,
    ab,fun i=>(priced i).2.2.2.2⟩
  · intro i
    have p:=row i
    unfold valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,no,nn,ne,_⟩:=p
    rw [mem,mem,mem,←stepN]
    exact ⟨no,nn,fun e=>ne ((stepN i).trans (congrArg Fin.val e)),.inl rfl⟩
  · intro i h j hj
    have p:=row i
    unfold valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩:=p
    have v:far c z (mate z i.val) j.val:=by
      obtain ⟨e0,e1,e2,e3,e4⟩:=ok h
      rw [mem] at hj
      rcases hj with rfl|g
      · exact e0
      rcases g with w|w|w|w <;> rw [w] <;> assumption
    unfold far at v
    simp only [Ne,Fin.ext_iff,←stepN,M,X]
    exact v
  · intro d j l
    rw [mem,rv d j l]
    exact (src d j l).2
  intro i h
  have p:=row i
  unfold valid at p
  dsimp only at p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩:=p
  apply Fin.ext
  rw [rv (X i) 1 (by have:=(priced (X i)).2.1;omega)]
  exact ok h
#print axioms grid
end
end RectangularH3.Read908
