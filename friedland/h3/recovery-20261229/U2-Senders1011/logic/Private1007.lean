import Pin1006
import Reserve1000
import Chart47
open RectangularH3
namespace RectangularH3.U2Sector40
open Module
set_option Elab.async false
set_option maxHeartbeats 5200000
variable {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem dedicateRows1007 {p m d s H t:ℕ} (hd:d+1≤H) (sm:s≤m)
    (dim:finrank ℂ V=m*d+s) (sp:0<s)
    (T:Fin p→Fin m→Submodule ℂ V)
    (U:Submodule ℂ (Fin (m+1)→V)) (pt:Fin (m+1))
    (one:finrank ℂ U=p*s+t)
    (inj:∀ x:U,x.val pt=0 → x=0)
    (shape:∀ i,∀ J:Finset (Fin m),finrank ℂ ↑(J.sup (T i))=min (m*d+s) (J.card*H))
    (survive:∀ i,∀ J:Finset (Fin m),d+J.card*H≤m*d+s →
      ∀ x:U,(J.sup (T i)).mkQ (x.val pt)=0 → x=0) :
    ∃ (D:Fin p→Submodule ℂ V) (C:Fin p→Fin m→Submodule ℂ V)
      (U':Submodule ℂ (Fin (m+1)→V)),
      (∀ l i, C l i≤T l i) ∧ (∀ l i, finrank ℂ (C l i)=d) ∧
      (∀ l,∀ f:Fin m→V, (∀ i,f i∈C l i) → (∑ i,f i)∈D l ∧ ((∑ i,f i)=0 → f=0)) ∧
      (∀ f,f∈U' ↔ f∈U ∧ ∀ l,f pt∈D l) ∧ finrank ℂ U'=t := by
  induction p generalizing U with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,U,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_,?_⟩
    · intro f;exact ⟨fun h=>⟨h,fun i=>Fin.elim0 i⟩,fun h=>h.1⟩
    simpa using one
  | succ p ih =>
    let P:(Fin (m+1)→V)→ₗ[ℂ]V:=LinearMap.proj pt
    have si:Function.Injective (P.domRestrict U):=LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr inj)
    have wide:=LinearMap.finrank_range_of_inj si
    rw [LinearMap.range_domRestrict,one,Nat.succ_mul] at wide
    have jt:=projection47 hd sm (T 0) (U.map P) (by omega) (shape 0)
    have joint:∀ J:Finset (Fin m), J.card*d+s≤finrank ℂ ↥(J.sup (T 0) ⊔ U.map P):=by
      apply jt
      intro J fine x h
      obtain ⟨v,hv,eq⟩:=x.property
      have key:=survive 0 J fine ⟨v,hv⟩ (by change (J.sup (T 0)).mkQ (P v)=0;rw [eq];exact h)
      apply Subtype.ext
      rw [←eq,show v=0 from congrArg Subtype.val key,map_zero]
      rfl
    have base (J:Finset (Fin m)):J.card*d≤finrank ℂ ↥(J.sup (T 0)):=by
      rw [shape]
      have cap:J.card≤m:=by simpa using J.card_le_univ
      exact le_min ((Nat.mul_le_mul_right _ cap).trans (Nat.le_add_right ..))
        (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.succ_mul] at one
    obtain ⟨D0,C0,U1,ci,cr,dir,_,mem,rank⟩:=
      dedicated47 (T 0) U pt dim sp (by omega) base joint
    let j:U1→ₗ[ℂ]U:=Submodule.inclusion (show U1≤U from fun f hf=>((mem f).mp hf).1)
    have zero (x:U1) (hz:j x=0):x=0:=Subtype.ext (congrArg (fun f:U=>f.val) hz)
    obtain ⟨D,C,U2,ci2,cr2,dir2,mem2,rank2⟩:=
      ih (fun i=>T i.succ) U1 (by omega) (fun x hx=>zero x (inj (j x) hx))
        (fun i=>shape i.succ)
        (fun i J fine x hx=>zero x (survive i.succ J fine (j x) hx))
    refine ⟨Fin.cons D0 D,Fin.cons C0 C,U2,?_,?_,?_,?_,rank2⟩
    · intro l
      refine Fin.cases ?_ (fun i=>?_) l
      · exact ci
      simpa only [Fin.cons_succ] using ci2 i
    · intro l
      refine Fin.cases ?_ (fun i=>?_) l
      · exact cr
      have same:Fin.cons (α:=fun _=>Fin m→Submodule ℂ V) C0 C i.succ=C i:=by rw [Fin.cons_succ]
      rw [same];exact cr2 i
    · intro l
      refine Fin.cases ?_ (fun i=>?_) l
      · exact dir
      simpa only [Fin.cons_succ] using dir2 i
    intro f
    rw [mem2,mem,Fin.forall_fin_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,and_assoc]

#print axioms dedicateRows1007

/-- Preserve a distinguished sender coordinate throughout the deformation. -/
theorem private1007 {m d s u p t z:ℕ} (sm:s≤m) (sp:0<s) (dt:d=s+p*s+t)
    (tp:0<t) (sz:s=z+1) (up:2≤u) (dim:finrank ℂ V=m*d+s)
    (T:Fin (m+1)→Submodule ℂ V) (R:Fin p⊕Unit→Fin m→Submodule ℂ V)
    (shape:∀q,∀ J:Finset (Fin m),finrank ℂ ↥(J.sup (R q))=min (m*d+s) (J.card*(d+u)))
    (uniform:∀q,∀ (J:Finset (Fin m)) (S:Finset (Fin (m+1))),
      min (m*d+s) (J.card*(d+u)+S.card*(d+u))≤finrank ℂ ↥(J.sup (R q) ⊔ S.sup T))
    (pt:Fin (m+1)) (j:Fin (t+z)↪Fin (m+1)) (skip:∀i,j i≠pt)
    (price:m*d+s≤(m-(t+z))*(d+u)) :
    ∃ (W:Fin (m+1)→Submodule ℂ V) (C:Fin p⊕Unit→Fin m→Submodule ℂ V)
        (D:Fin p→Submodule ℂ V) (U':Submodule ℂ (Fin (m+1)→V))
        (A:Fin (m+1)→U'→ₗ[ℂ]V) (G:V→ₗ[ℂ](Fin (z+1)→ℂ)),
      (∀i,W i≤T i) ∧ (∀i,finrank ℂ (W i)=d) ∧
      (∀q i,C q i≤R q i) ∧ (∀q i,finrank ℂ (C q i)=d) ∧
      (∀q,∀f:Fin m→V,(∀i,f i∈C q i)→(∑i,f i)=0→∀i,f i=0) ∧
      (∀q:Fin p,∀f:Fin m→V,(∀i,f i∈C (.inl q) i)→(∑i,f i)∈D q) ∧
      (∀f:Fin (m+1)→V,(∀i,f i∈W i)→(∑i,f i)=0 → (∀l,f pt∈D l) →
        ∃x:U',∀i,f i=A i x) ∧
      (∀i,∀v∈C (.inr ()) i,G v=0) ∧
      Function.Injective (border49 z (fun i=>G.comp (A (j i)))) := by
  classical
  obtain ⟨g,mem,ind⟩:=manyCuts47 (d:=d) T R (by omega) shape uniform
  have ordinary (S:Finset (Fin (m+1)×Fin d)) (cap:S.card≤m*d+s):
      LinearIndependent ℂ (fun k:↥S=>g k.val):=by
    exact LinearIndependent.of_comp (Finset.sup ∅ (R (.inr ()))).mkQ
      (ind (.inr ()) ∅ S (by simpa using cap))
  obtain ⟨U,B,one,rank,cut,src⟩:=manyKernel47 sm sp (by omega) dim g ordinary
  have joint (q:Fin p⊕Unit) (J:Finset (Fin m)) (k:ℕ) (e:Fin k ↪ Fin (m+1))
      (fit:k*d+J.card*(d+u)≤m*d+s) :
      LinearIndependent ℂ (fun l:Fin k×Fin d=>(J.sup (R q)).mkQ (g (e l.1,l.2))):=by
    let a:Fin k×Fin d→Fin (m+1)×Fin d:=fun l=>(e l.1,l.2)
    have ia:Function.Injective a:=by
      intro x y h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun l:Fin (m+1)×Fin d=>l.2) h)
    let S:=Finset.univ.image a
    let b:Fin k×Fin d→↥S:=fun l=>⟨a l,Finset.mem_image_of_mem a (Finset.mem_univ l)⟩
    have ib:Function.Injective b:=fun _ _ h=>ia (congrArg Subtype.val h)
    have size:S.card=k*d:=by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ ia,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin]
    exact (ind q J S (by rw [size];exact fit)).comp b ib
  have injAt (f:U) (pt:Fin (m+1)) (zero:f.val pt=0):f=0:=by
    have hsrc:=(src f.val).mp f.property
    let e:Fin m ↪ Fin (m+1):=pt.succAboveEmb
    let W:Submodule ℂ V:=(∅:Finset (Fin m)).sup (R (.inr ()))
    have h:(∑ j,W.mkQ (f.val (e j)))=0:=by
      rw [←map_sum]
      have tot:=hsrc.2
      rw [Fin.sum_univ_succAbove _ pt,zero,zero_add] at tot
      rw [show (∑ j,f.val (e j))=0 from tot,map_zero]
    have dead:=relativeArray43 (m:=m) (d:=d) W (fun l=>g (e l.1,l.2)) (joint (.inr ()) ∅ m e (by simp))
      (fun j=>f.val (e j)) (fun j=>by have t:=hsrc.1 (e j);rw [cut] at t;exact t) h
    apply Subtype.ext
    funext j
    by_cases eq:j=pt
    · exact eq.symm ▸ zero
    obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq eq
    exact dead k
  have survive (l:Fin p) (J:Finset (Fin m)) (cap:d+J.card*(d+u)≤m*d+s)
      (x:U) (hx:(J.sup (R (.inl l))).mkQ (x.val pt)=0):x=0:=by
    let e:Fin 1↪Fin (m+1):=⟨fun _=>pt,fun i j _=>Subsingleton.elim i j⟩
    have known:=joint (.inl l) J 1 e (by simpa using cap)
    have dies:=relativeArray43 (m:=1) (d:=d) (J.sup (R (.inl l)))
      (fun k=>g (e k.1,k.2)) known (fun _=>x.val pt)
      (fun _=>by have t:=((src x.val).mp x.property).1 pt;rw [cut] at t;exact t)
      (by simp only [hx,Finset.sum_const_zero]) 0
    exact injAt x pt dies
  obtain ⟨D,C,U',ci,cr,dir,keep,n⟩:=dedicateRows1007 (H:=d+u) (t:=t) (by omega) sm dim sp
    (fun i=>R (.inl i)) U pt (by omega) (fun x=>injAt x pt) (fun i=>shape (.inl i)) survive
  have sub (i):B i≤T i:=by
    rw [cut]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact mem (i,k)
  have cover:((insert pt (Finset.univ.image j))ᶜ).sup T=⊤:=by
    let S:Finset (Fin (m+1)):=(insert pt (Finset.univ.image j))ᶜ
    have h:=uniform (.inr ()) ∅ S
    have outside:pt∉Finset.univ.image j:=by
      intro h
      obtain ⟨i,_,e⟩:=Finset.mem_image.mp h
      exact skip i e
    have card:S.card=m-(t+z):=by
      unfold S
      rw [Finset.card_compl,Finset.card_insert_of_notMem outside,
        Finset.card_image_of_injective _ j.injective,Finset.card_univ,
        Fintype.card_fin,Fintype.card_fin]
      omega
    rw [Finset.card_empty,zero_mul,zero_add,Finset.sup_empty,bot_sup_eq,card,min_eq_left price] at h
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (dim.le.trans h))
  have other (i:Fin (m+1)):∃a,a≠i:=by
    let x:Fin m:=⟨0,by omega⟩
    exact ⟨i.succAbove x,i.succAbove_ne x⟩
  have nz (x:U') (i) (h:x.val i=0):x=0:=by
    let k:U:=⟨x.val,((keep x.val).mp x.property).1⟩
    exact Subtype.ext (congrArg (fun y:U=>y.val) (injAt k i h))
  have sense (f): f∈U' ↔ ((∀i,f i∈B i) ∧ (∑i,f i)=0) ∧ f pt∈(⨅l,D l):=by
    rw[keep,src,Submodule.mem_iInf]
  subst s
  obtain ⟨C',G,ci',cr',dir',cg,full⟩:=reserve1000 (m:=m) (d:=d) (H:=d+u) sp
    (by omega) (by omega) dim T (R (.inr ())) (uniform (.inr ()))
  obtain ⟨W,A,wi,wr,read,test⟩:=pin1006 T B sub rank pt (⨅l,D l) U' n tp sense nz
    other j skip G (fun i=>full (j i)) cover
  refine ⟨W,Sum.elim C (fun _=>C'),D,U',A,G,wi,wr,?_,?_,?_,?_,?_,cg,test⟩
  · rintro (i|⟨⟩)
    · exact ci i
    exact ci'
  · rintro (i|⟨⟩)
    · exact cr i
    exact cr'
  · rintro (i|⟨⟩) f hf hs
    · intro k
      exact congrFun ((dir i f hf).2 hs) k
    exact dir' f hf hs
  · exact fun q f hf=>(dir q f hf).1
  exact fun f h v k=>read f h v (by rw [Submodule.mem_iInf];exact k)
#print axioms private1007
end RectangularH3.U2Sector40
