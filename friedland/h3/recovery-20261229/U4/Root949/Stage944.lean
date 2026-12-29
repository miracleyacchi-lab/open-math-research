import Read908
import Mix942
import Mixed913
namespace RectangularH3.Join914
open Read908 V24Central.Paired70 Distant321 Route906
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 152000
variable {a b c r z y s v p : ℕ}
structure Parcel (a b c r s v p:ℕ) where
  G:Mixed912 a b c r
  bal:Mix942.balance a b c r s v p
  fr:Mix918.frame a b c r s v p
  sizes:∀ i,G.K i=(if v≤ i.val ∧ i.val<2*v then s+1 else s)
  single:∀ i,G.single i ↔ 2*v≤ i.val
  next:∀ i,G.single i → G.single (G.mate i)
  paid:∀ i,G.paired i=1 → G.single i ∨ i.val<v
  stay:∀ i:Fin c,i.val<v → (G.mate i).val<v
  tag:∀ i:Fin c,i.val<v → G.paired i=1 → G.single (G.tag i)
  fresh:∀ d j,j<G.K d → Mix918.fresh c s v d.val j (G.rt d j).val
  fixed:∀ i:Fin c,i.val<v → (∑ d∈G.crew i,if G.paired i=1 ∧ d=G.tag i then 0 else
    ∑ j∈(Finset.range s).filter (fun j=>G.rt d j=i),2*j)=
    if G.paired i=1 ∨ G.paired (G.mate i)=1 then 2*(p-1) else 2*p

theorem supply944 (verified:Mix942.check a b c r s v p z y=true):
    Nonempty (Parcel a b c r s v p) := by
  obtain ⟨bal,rows⟩:=Mix942.read verified
  have fr:=bal.2.2.2.2.2.2
  have hc:0<c:=by have:=fr.2.1;have:=fr.2.2.1;omega
  have ab:a≤b:=fr.2.2.2.2.1
  have high:5≤c:=by
    have lo:=fr.1
    have ve:=fr.2.2.1
    have ha:=fr.2.2.2.1
    have eq:=fr.2.2.2.2.2.1
    have room:=fr.2.2.2.2.2.2.2.2.1
    by_contra! t
    have w:=Nat.mul_le_mul_right s (show c≤4 by omega)
    omega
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
  let R:Fin c→ℕ→Fin c:=fun i j=>if h:j<K i then ⟨atJ (box y i.val) j,(src i j h).1.1⟩ else i
  let D:Fin c→Finset (Fin c):=fun i=>set4 (X i) (Y i) (U i) (V i)
  have rv (i:Fin c) (j:ℕ) (lt:j<K i):(R i j).val=atJ (box y i.val) j:=by
    simp only [R,dif_pos lt]
  have mem (i q:Fin c):i∈D q ↔ hit z q.val i.val:=by
    simp only [D,set4,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,X,Y,U,V,Route906.hit]
  have wt (i:Fin c) (g:Fin c→ℕ) :
      (∑d∈D i,g d)=g (X i)+(g (Y i)+(g (U i)+g (V i))):=by
    have p:=row i
    unfold Mix942.valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,v1,v2,v3,v4,v5,v6,_⟩:=p
    exact weight ⟨v1,v2,v3,v4,v5,v6⟩ g
  have priced (i:Fin c) :
      T i+r=c*K i+T (finRotate c i) ∧ 5≤K i ∧ 2*K i≤a ∧
      (2*v≤ i.val → K i+(∑d∈D i,K d)+3≤b) ∧
      (2*v≤ i.val → (a-K i)*(b-K i)+F i≤r-K i+
        (∑ d∈D i,∑ j∈(Finset.range (K d)).filter (fun j=>R d j=i),2*j)+F (M i)):=by
    have p:=row i
    unfold Mix942.valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,net,lo,hi,fit,bill,_⟩:=p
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
  refine ⟨⟨⟨fun i=>2*v≤ i.val,K,R,D,X,F,fun i=>by unfold F Route906.mark;omega,M,
    fun i=>Fin.ext (row i).2.1,fun i=>(row i).2.2.1,?_,?_,?_,?_,high,total,fun i=>(priced i).2.1,
    fun i=>(priced i).2.2.2.1,fun i j=>by have:=(priced i).2.2.1; have:=(priced j).2.2.1;omega,
    ab,fun i=>(priced i).2.2.2.2⟩,bal,fr,?_,fun _=>Iff.rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    have p:=row i
    unfold Mix942.valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,no,nn,ne,_⟩:=p
    rw [mem,mem,mem,←stepN]
    exact ⟨no,nn,fun e=>ne ((stepN i).trans (congrArg Fin.val e)),.inl rfl⟩
  · intro i h j hj
    have p:=row i
    unfold Mix942.valid at p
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
  · intro i h
    have p:=row i
    unfold Mix942.valid at p
    dsimp only at p
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩:=p
    apply Fin.ext
    rw [rv (X i) 1 (by have:=(priced (X i)).2.1;omega)]
    exact ok h

  · intro i
    have h:=row i
    unfold Mix942.valid at h
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sz,_⟩:=h
    exact sz
  · intro i
    have h:=row i
    unfold Mix942.valid at h
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ne,_⟩:=h
    exact ne
  · intro i
    have h:=row i
    unfold Mix942.valid at h
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pa,_⟩:=h
    exact pa
  · intro i
    have h:=row i
    unfold Mix942.valid at h
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,get,_⟩:=h
    exact get
  · intro i
    have h:=row i
    unfold Mix942.valid at h
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,get,_⟩:=h
    exact get
  · intro i j hj
    change Mix918.fresh c s v i.val j (R i j).val
    rw [rv i j hj]
    exact (src i j hj).1
  intro i ih
  have h:=row i
  unfold Mix942.valid at h
  dsimp only at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fx⟩:=h
  have eq (d:Fin c) : (∑ j∈(Finset.range s).filter (fun j=>R d j=i),2*j)=units (box y d.val) i.val s:=by
    have t:=row d
    unfold Mix942.valid at t
    dsimp only at t
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sz,_⟩:=t
    have sk:s≤K d:=by unfold K;rw [sz];split <;> omega
    exact unit_count (R d) _ _ i (fun j lt=>rv d j (lt.trans_le sk))
  have d:=row i
  unfold Mix942.valid at d
  dsimp only at d
  obtain ⟨_,_,_,_,_,_,_,v1,v2,v3,_⟩:=d
  have xa:Y i≠X i:=fun e=>v1 (congrArg Fin.val e.symm)
  have xb:U i≠X i:=fun e=>v2 (congrArg Fin.val e.symm)
  have xc:V i≠X i:=fun e=>v3 (congrArg Fin.val e.symm)
  change (∑ d∈D i,if F i=1 ∧ d=X i then 0 else
     ∑ j∈(Finset.range s).filter (fun j=>R d j=i),2*j)=
     if F i=1 ∨ F (M i)=1 then 2*(p-1) else 2*p
  rw [wt]
  simp only [xa,xb,xc,and_true,and_false,if_false,eq]
  exact fx ih
#print axioms supply944
end
end RectangularH3.Join914
