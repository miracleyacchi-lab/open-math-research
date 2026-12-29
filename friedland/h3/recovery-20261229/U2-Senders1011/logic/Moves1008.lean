import Root49
import Install999
import Reserve1004
import Private1007
open RectangularH3 RectangularH3.Gale
namespace RectangularH3.U2Sector40
open Module
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000


variable {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
/-- Separate the private inputs before moving the shared sender. -/
theorem prePrivate1005 {k m d s u t z:ℕ} (sm:s<m) (tp:2≤t) (up:2≤u) (dt:d=s+t)
    (sk:s=k*t+(z+1)) (kt:k+(t+z)≤m) (dim:finrank ℂ V=m*d+s)
    (T:(Fin k⊕Unit)×Fin (m+1)→Submodule ℂ V) (R:Fin m→Submodule ℂ V)
    (shape:∀ J:Finset (Fin m),finrank ℂ ↥(J.sup R)=min (m*d+s) (J.card*(d+u)))
    (uniform:∀ (J:Finset (Fin m)) (S:Finset ((Fin k⊕Unit)×Fin (m+1))),
      min (m*d+s) (J.card*(d+u)+S.card*(d+u))≤finrank ℂ ↥(J.sup R ⊔ S.sup T))
    (pt:Fin (m+1)) :
    ∃ (B:(Fin k⊕Unit)→Fin (m+1)→Submodule ℂ V) (C:Fin m→Submodule ℂ V)
      (U:(Fin k⊕Unit)→Submodule ℂ (Fin (m+1)→V)),
      (∀ i l,B i l≤T (i,l)) ∧ (∀ i l,finrank ℂ (B i l)=d) ∧
      (∀i,C i≤R i) ∧ (∀i,finrank ℂ (C i)=d) ∧
      (∀ i f,f∈U i ↔ (∀l,f l∈B i l) ∧ (∑l,f l)=0) ∧
      (∀i,finrank ℂ (U i)=t) ∧ (∀i,∀x:U i,∀j,x.val j=0→x=0) ∧
      let L:=pool48 pt (fun i=>U (.inl i))
      Function.Injective L ∧
      (∀ f:Fin m→V, (∀ i,f i∈C i)→(∑i,f i)∈L.range→∀i,f i=0) ∧
      ∃G:V→ₗ[ℂ](Fin (z+1)→ℂ), (∀v∈L.range,G v=0) ∧
        (∀i,∀v∈C i,G v=0) ∧ (∀i,(G.domRestrict (T (.inr (),i))).range=⊤) := by
  classical
  obtain ⟨B,U,sub,rk,rank,src,hit,joint⟩:=coupled48 sm.le (by omega) dt T R dim
    (by omega) shape uniform
  let I:Type:=Fin k⊕Unit
  let U' (i:Fin k):=U (.inl i)
  let L:=pool48 pt U'
  let W:=L.range
  let e:Fin k→I×Fin (m+1):=fun i=>(.inl i,pt)
  have ie:Function.Injective e:=fun _ _ h=>Sum.inl.inj (congrArg Prod.fst h)
  have before (J:Finset (Fin m)) (fit:k*d+J.card*(d+u)≤m*d+s)
      (f:(i:Fin k)→U' i) (hf:L f∈J.sup R):f=0:=by
    have zero:=joint e ie J (by simpa using fit) (fun i=>(f i).val pt)
      (fun i=>((src _ _).mp (f i).property).1 pt) hf
    exact funext (fun i=>hit _ (f i) _ (zero i))
  have inj:Function.Injective L:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply before ∅ (by simpa using (Nat.mul_le_mul_right d (show k≤m by omega)).trans (Nat.le_add_right _ s)) f
    rw [hf];exact Submodule.zero_mem _
  have wr:finrank ℂ W+(z+1)=s:=by
    dsimp only [W]
    rw [LinearMap.finrank_range_of_inj inj,finrank_pi_fintype]
    simp [U',rank,sk]
  have bank (J:Finset (Fin m)):
      J.card*d+finrank ℂ W≤finrank ℂ ↥(W⊔J.sup R):=by
    have jm:J.card≤m:=by simpa using J.card_le_univ
    have jmul:=Nat.mul_le_mul_right d jm
    have sh:=shape J
    rw [Nat.mul_add] at sh
    by_cases big:s≤J.card*u
    · have inc:=Submodule.finrank_mono (show J.sup R≤W⊔J.sup R from le_sup_right)
      omega
    have low:=Nat.mul_le_mul_left J.card up
    have high:=Nat.mul_le_mul_left k tp
    have fit:k*d+J.card*(d+u)≤m*d+s:=by
      have z:=Nat.mul_le_mul_right d (show k+J.card≤m by omega)
      rw [Nat.add_mul] at z
      rw [Nat.mul_add]
      omega
    have alive:Function.Injective ((J.sup R).mkQ.domRestrict W):=by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      obtain ⟨v,hv⟩:=x.property
      have mem:x.val∈J.sup R:=(Submodule.Quotient.mk_eq_zero _).mp hx
      have zero:=before J fit v (hv.symm ▸ mem)
      apply Subtype.ext
      rw [←hv,zero,map_zero]
      rfl
    have sz:=LinearMap.finrank_range_of_inj alive
    rw [LinearMap.range_domRestrict] at sz
    rw [sup_comm,←relativeRank43,sz]
    omega
  have quot:finrank ℂ (V ⧸ W)=m*d+(z+1):=by
    have h:=W.finrank_quotient_add_finrank
    omega
  have mix (J:Finset (Fin m)) (i:Fin (m+1)):
      J.card*d+(z+1)+finrank ℂ W≤finrank ℂ ↥(J.sup R⊔T (.inr (),i)):=by
    have h:=uniform J {(.inr (),i)}
    rw[Finset.card_singleton,one_mul,Finset.sup_singleton] at h
    have jm:J.card≤m:=by simpa using J.card_le_univ
    have limit:=Nat.mul_le_mul_right d jm
    have inc:=Nat.mul_le_mul_left J.card (show d≤d+u by omega)
    omega
  obtain ⟨C,G,ci,cr,dir,wg,cg,full⟩:=reserve1004 (by omega:0<z+1) W quot
    (fun i=>T (.inr (),i)) R bank mix
  exact ⟨B,C,U,sub,rk,ci,cr,src,rank,hit,inj,dir,G,wg,cg,full⟩



theorem seed1005 {a b r m k d s t z:ℕ} (a5:5≤a) (sm:s<m) (tp:2≤t)
    (dt:d=s+t) (sk:s=k*t+(z+1)) (kt:k+(t+z)≤m) (supply:m*d+s≤(m+1-(t+z))*(d+(a-3)))
    (small:d<b-a+2) (eq:m*d+s=L a b+d) (total:r+(m*d+s)=a*b)
    (width:(k+2)*m+k+1≤b) (pt:Fin (m+1)) (j:Fin (t+z)↪Fin (m+1))
    (label:labels48 k (Fin (m+1)) (Fin m)↪Fin r) :
    Contact.Generic (fun node:Nodal.Vars (Fin a) (Fin b) (Fin r)→ℂ =>
      GaleDirect (fun i:cols49 (t+z) z k (Fin (m+1)) (Fin m)=>label (owner49 i))
        (gamma43 (duo48 pt (signed49 z j))) (Xat node) (Yat node)) := by
  classical
  let P:=Fin (m+1)
  let Q:=Fin m
  let I:=cols49 (t+z) z k P Q
  let N:=labels48 k P Q
  let n:=(k+2)*m+k+1
  let η:N≃Fin n:=Fintype.equivFinOfCardEq (by
    simp only [N,labels48,P,Q,n,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    ring)
  let K:=η.symm.toEmbedding.trans label
  let rep:I→Fin n:=fun i=>η (owner49 i)
  obtain ⟨T,rank,carry⟩:=precut47 (J:=send48 (Cut49 (t+z) (z+1)) k (Cut49 (t+z) z)⊕Cut49 (t+z) (z+1)) a5
    (by omega) small eq total width K rep
  let V:=Fin (m*d+s)→ℂ
  let l (x:(Fin k⊕Unit)×P):=η (.inl x)
  let u (q:Q):=η (.inr q)
  have il:Function.Injective l:=fun _ _ h=>Sum.inl.inj (η.injective h)
  have iu:Function.Injective u:=fun _ _ h=>Sum.inr.inj (η.injective h)
  have dim:finrank ℂ V=m*d+s:=by rw [finrank_pi,Fintype.card_fin]
  have shape (J:Finset Q):finrank ℂ ↥(J.sup (T ∘ u))=min (m*d+s) (J.card*(d+(a-3))):=by
    rw [←Finset.sup_image J u T,rank,Finset.card_image_of_injective _ iu,min_comm]
  have uniform (J:Finset Q) (S:Finset ((Fin k⊕Unit)×P)):
      min (m*d+s) (J.card*(d+(a-3))+S.card*(d+(a-3)))≤
        finrank ℂ ↥(J.sup (T ∘ u) ⊔ S.sup (T ∘ l)):=by
    have sep:Disjoint (J.image u) (S.image l):=by
      apply Finset.disjoint_left.mpr
      intro x hr hl
      obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hr
      obtain ⟨p,_,same⟩:=Finset.mem_image.mp hl
      exact Sum.inl_ne_inr (η.injective same)
    rw [←Finset.sup_image J u T,←Finset.sup_image S l T,←Finset.sup_union,rank,
      Finset.card_union_of_disjoint sep,Finset.card_image_of_injective _ iu,
      Finset.card_image_of_injective _ il,Nat.add_mul,min_comm]
  let e:P→(Fin k⊕Unit)×P:=fun p=>(.inr (),p)
  let T':=T ∘ l ∘ e
  have ie:Function.Injective e:=fun _ _ h=>congrArg Prod.snd h
  have both (J:Finset Q) (S:Finset P):
      min (m*d+s) (J.card*(d+(a-3))+S.card*(d+(a-3)))≤
        finrank ℂ ↥(J.sup (T ∘ u) ⊔ S.sup T'):=by
    have h:=uniform J (S.image e)
    rw[Finset.card_image_of_injective _ ie,Finset.sup_image] at h
    exact h
  obtain ⟨B₀,C,U,sub,rk,ci,cr,src,rankU,nz,inj,dir,G,wg,cg,full⟩:=
    prePrivate1005 sm tp (by omega:2≤a-3) dt sk kt dim (T ∘ l) (T ∘ u) shape uniform pt
  let v:Fin k⊕Unit:=.inr ()
  have others (i:P):∃p:P,p≠i:=by
    let p:Fin m:=⟨0,by omega⟩
    exact ⟨i.succAbove p,i.succAbove_ne p⟩
  have cover:((Finset.univ.image j)ᶜ).sup T'=⊤:=by
    let S:Finset P:=(Finset.univ.image j)ᶜ
    have h:=both ∅ S
    have card:S.card=m+1-(t+z):=by
      rw [show S=(Finset.univ.image j)ᶜ from rfl,Finset.card_compl,
        Finset.card_image_of_injective _ j.injective,Finset.card_univ,
        Fintype.card_fin,Fintype.card_fin]
    rw [Finset.card_empty,zero_mul,zero_add,Finset.sup_empty,bot_sup_eq,card,min_eq_left supply] at h
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (dim.le.trans h))
  have localCut : ∃ (B:P→Submodule ℂ V) (A:P→U v→ₗ[ℂ]V),
      (∀i,B i≤T' i) ∧ (∀i,finrank ℂ (B i)=d) ∧
      (∀f:P→V,(∀i,f i∈B i)→(∑i,f i)=0 → ∃w:U v,∀i,f i=A i w) ∧
      Function.Injective (border49 z (fun i=>G.comp (A (j i)))) := by
    exact install999 T' (B₀ v) (sub v) (rk v) (U v) (rankU v) (by omega)
      (src v) (nz v) others j G (fun i=>full (j i)) cover
  obtain ⟨B,Ashared,bi,br,read,test⟩:=localCut
  let Z:Fin k⊕Unit→P→Submodule ℂ V:=Sum.elim (fun i=>B₀ (.inl i)) (fun _=>B)
  have bi' i p:Z i p≤T (l (i,p)):=by
    cases i with
    | inl i=>exact sub (.inl i) p
    | inr i=>exact bi p
  have br' i p:finrank ℂ (Z i p)=d:=by
    cases i with
    | inl i=>exact rk (.inl i) p
    | inr i=>exact br p
  let W (b:Fin n):=Sum.elim (fun p=>Z p.1 p.2) C (η.symm b)
  have wl i p:W (l (i,p))=Z i p:=by dsimp only [W,l];rw [η.symm_apply_apply];rfl
  have wr q:W (u q)=C q:=by dsimp only [W,u];rw [η.symm_apply_apply];rfl
  have inside (z):W z≤T z:=by
    obtain ⟨⟨i,p⟩|q,rfl⟩:=η.surjective z
    · rw [show η (.inl (i,p))=l (i,p) from rfl,wl];exact bi' i p
    rw [show η (.inr q)=u q from rfl,wr];exact ci q
  have rk' (z):finrank ℂ (W z)=d:=by
    obtain ⟨⟨i,p⟩|q,rfl⟩:=η.surjective z
    · rw [show η (.inl (i,p))=l (i,p) from rfl,wl];exact br' i p
    rw [show η (.inr q)=u q from rfl,wr];exact cr q
  let Γ:send48 (Cut49 (t+z) (z+1)) k (Cut49 (t+z) z)⊕Cut49 (t+z) (z+1)→I→ℂ:=gamma43 (duo48 pt (signed49 z j))
  have pass (f:I→V) (hf:∀i,f i∈W (rep i)) (row:∀l,(∑i,Γ l i • f i)=0):∀i,f i=0:=by
    obtain ⟨send,recv⟩:=(rows49 pt j f).mp row
    let U' (i:Fin k):=U (.inl i)
    let A (J:Cut49 (t+z) (z+1)) (i:Fin k):U' i:=⟨fun p=>f (.inl (.inl (J,i),p)),(src _ _).mpr
      ⟨fun p=>by change f (.inl (.inl (J,i),p)) ∈ Z (.inl i) p; rw [←wl];exact hf (.inl (.inl (J,i),p)),send (.inl (J,i))⟩⟩
    have get (K:Cut49 (t+z) z):∃x:U v,∀p,f (.inl (.inr K,p))=Ashared p x:=by
      refine read (fun p=>f (.inl (.inr K,p))) ?_ (send (.inr K))
      intro p
      change f (.inl (.inr K,p))∈Z (.inr ()) p
      rw[←wl (.inr ())]
      exact hf (.inl (.inr K,p))
    choose x hx using get
    let w (J:Cut49 (t+z) (z+1)) (q:Fin m):=f (.inr (J,q))
    have cw (J q):w J q∈C q:=by rw [←wr];exact hf (.inr (J,q))
    let L:=pool48 pt U'
    let block (J:Cut49 (t+z) (z+1)):=∑i,sign49 i • Ashared (j (ord49 J i)) (x (face49 J i))
    have total (J):L (A J)+block J+(∑q,w J q)=0:=by
      have h:=recv J
      simp_rw [hx] at h
      exact h
    have kill:x=0:=by
      apply test
      rw [map_zero]
      funext J
      have first:G (L (A J))=0:=wg _ ⟨A J,rfl⟩
      have last:G (∑q,w J q)=0:=by
        rw [map_sum]
        exact Finset.sum_eq_zero (fun q _=>cg q _ (cw J q))
      have key:=congrArg G (total J)
      rw [map_add,map_add,first,zero_add,last,add_zero,map_zero] at key
      dsimp only [block] at key
      rw [map_sum] at key
      simp_rw [map_smul] at key
      exact key
    have leftover (J):L (A J)+(∑q,w J q)=0:=by
      simpa only [block,kill,Pi.zero_apply,map_zero,smul_zero,Finset.sum_const_zero,
        add_zero] using total J
    have dead (J):∀q,w J q=0:=by
      apply dir _ (cw J)
      exact ⟨-A J,by rw [map_neg,eq_neg_of_add_eq_zero_left (leftover J),neg_neg]⟩
    have all (J):A J=0:=by
      apply inj
      simpa only [map_zero,dead J,Finset.sum_const_zero,add_zero] using leftover J
    rintro (⟨⟨J,i⟩|K,p⟩|⟨J,q⟩)
    · exact congrFun (congrArg Subtype.val (congrFun (all J) i)) p
    · rw[hx,kill,Pi.zero_apply,map_zero]
    exact dead J q
  have actual:=carry W Γ inside rk' pass
  have align:(fun i=>K (rep i))=(fun i:I=>label (owner49 i)):=by
    funext i
    change label (η.symm (η (owner49 i)))=_
    rw [η.symm_apply_apply]
  rw [align] at actual
  exact generic_gale _ _ actual

end RectangularH3.U2Sector40

open RectangularH3 RectangularH3.Gale RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.U2Sector40
set_option maxHeartbeats 4000000

theorem movingGrid1005 {a b c d k t z:ℕ} (st:Strict a b c) (a5:5≤a)
    (eq:deficit a b c=L a b+d)
    (tp:2≤t) (dt:d=deficit a b c%d+t) (sk:deficit a b c%d=k*t+(z+1))
    (small:d<b-a+2) (sm:deficit a b c%d<deficit a b c/d)
    (kt:k+(t+z)≤deficit a b c/d)
    (supply:deficit a b c≤(deficit a b c/d+1-(t+z))*(d+(a-3))) (width:(k+2)*(deficit a b c/d)+k+1≤b) :
    GridSpan a b c (expected a b c) := by
  let E:=deficit a b c
  let r:=expected a b c
  let h:=r-c
  let s:=E%d
  let m:=E/d
  change d=s+t at dt
  change s=k*t+(z+1) at sk
  change s<m at sm
  change k+(t+z)≤m at kt
  change (k+2)*m+k+1≤b at width
  have dp:2≤d:=by omega
  have ab:=st.ordered₁
  have rp:0<r:=(strict_rank_range0143 st).1
  have total:r+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
  have size:d*m+s=E:=Nat.div_add_mod E d
  have val:m*d+s=E:=by rw [Nat.mul_comm];exact size
  have cover:s≤(a-3)*m:=by
    have lim:=Nat.mul_le_mul_right m (show 1≤a-3 by omega)
    omega
  have bill:d*r≤E*h:=by
    have raw:=(u2_original_rank_supplies_the_exact_physical_period_slack st (by omega) eq).2
    dsimp only [r,h,E]
    omega
  have cr:c<r:=by
    by_contra! no
    have hz:h=0:=Nat.sub_eq_zero_of_le no
    rw [hz,Nat.mul_zero] at bill
    exact (Nat.not_le.mpr (Nat.mul_pos (by omega:0<d) rp)) bill
  by_cases cheap:(k+1)*r≤((k+1)*m+k)*h
  · have bound:E≤2*b:=by change E=L a b+d at eq;unfold L at eq;omega
    have fit:d*((k+1)*m+k)≤(k+1)*E:=by
      rw [←size,dt]
      nlinarith only [sk,Nat.zero_le z]
    have pb:(k+1)*m+k≤b:=by
      have h:=Nat.mul_le_mul_right m (show k+1≤k+2 by omega)
      omega
    exact ratio42 st a5 eq dp bound (by omega:0<k+1) pb fit cover cheap
  let u:=r-h*m
  let y:=h-u
  let x:=u-y*k
  obtain ⟨short,n,rows,split,xp,yp,cost⟩:=pay49 dt sk tp
    (by rw [size];exact bill : d*r≤(d*m+s)*h) (lt_of_not_ge cheap)
  change y*k+x=u at split
  change u+y=h at rows
  change u+h*m=r at n
  let η:senders48 y k x ≃ Fin u:=Fintype.equivFinOfCardEq (by
    simp only [senders48,send48,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact split)
  obtain ⟨ℓ⟩:=roster47 (by omega:0<d) (by omega:s≤d) size bill short
  have direct:=firstRow47 st a5 eq dp small cover
  have bank:=actualBank48 (by omega:0<a) (by omega:0<b) (by omega:r≤a*b)
    (d:=d) (m:=m) (s:=s) eq val.symm sm direct ℓ
  have teq:m*d+s=L a b+d:=val.trans eq
  have tt:r+(m*d+s)=a*b:=by rw [val];exact total
  let j:Fin (t+z)↪Fin (m+1):=Fin.castLEEmb (by omega)
  obtain ⟨X,Y,Γ,result⟩:=global49 (by omega:0<t) sk dt xp yp cost ℓ η 0 j bank
    (fun i q=>seed1005 a5 sm tp dt sk kt (by rw [val];exact supply) small teq tt width 0 j (local48 ℓ η i q))
  apply completeGale43 cr _ _ (mark48 ℓ η) Γ X Y result
  · simp only [cols48,send48,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [split]
    nlinarith only [n,congrArg (·*m) rows]
  simp only [senders48,send48,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact (congrArg (·+y) split).trans rows
#print axioms movingGrid1005

end RectangularH3.U2Sector40

open RectangularH3 RectangularH3.Gale
namespace RectangularH3.U2Sector40
open Module
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option maxRecDepth 120000
noncomputable section
variable {X Y P Q V:Type} [Fintype X] [Fintype Y] [Fintype P] [Fintype Q]
  [DecidableEq X] [DecidableEq P] [DecidableEq Y] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V] {p:ℕ}

theorem mix1008 (pt:P) (B:X→P→Set V) (C:(X×Fin p)⊕Y→Q→Set V)
    (U:X→Submodule ℂ (P→V)) (D:(X×Fin p)⊕Y→Submodule ℂ V)
    (source:∀ i (f:P→V),(∀ l,f l∈B i l)→(∑ l,f l)=0→
      (∀ h,f pt∈D (.inl (i,h)))→f∈U i)
    (target:∀ j (f:Q→V), (∀ q,f q∈C j q) →
      (∑ q, f q)∈D j ∧ ((∑ q, f q)=0 → f=0))
    {s t:ℕ} (cost:Fintype.card X*t≤Fintype.card Y*s)
    (sender:∀ i, Module.finrank ℂ (U i) ≤ t)
    (receiver:∀ j, s ≤ Module.finrank ℂ (V ⧸ D (.inr j)))
    (localSpan:∀ i (w:U i), w≠0 → ∀ j, D (.inr j) ⊔ Submodule.span ℂ (Set.range w.val)=⊤) :
    ∃g:Y→X×P→ℂ,∀ f:(X×P)⊕(((X×Fin p)⊕Y)×Q)→V,
      (∀i l,f (.inl (i,l))∈B i l)→(∀j q,f (.inr (j,q))∈C j q)→
      (∀j,(∑k,gamma43 (dedicatedWeights47 pt g) j k • f k)=0)→∀k,f k=0:=by
  let D':Y→Submodule ℂ V:=fun j=>D (.inr j)
  obtain ⟨g,hg⟩:=mixInjective43 U D' cost sender receiver localSpan
  refine ⟨g,?_⟩
  intro f fb fc row
  let w:=dedicatedWeights47 (p:=p) pt g
  have hr (j:(X×Fin p)⊕Y):(∑ k:X×P,w j k • f (.inl k))+(∑ q:Q,f (.inr (j,q)))=0:=by
    have eq:=row (.inr j)
    rw [Fintype.sum_sum_type] at eq
    simpa only [gamma43,diag43] using eq
  have recs (j):=target j (fun q=>f (.inr (j,q))) (fc j)
  have hu (i:X):(fun l:P=>f (.inl (i,l)))∈U i:=by
    apply source i _ (fb i)
    · have eq:=row (.inl i)
      rw [Fintype.sum_sum_type] at eq
      simpa only [gamma43,zero_smul,Finset.sum_const_zero,add_zero,diag43] using eq
    intro l
    let j:(X×Fin p)⊕Y:=.inl (i,l)
    have lead:(∑ k:X×P,w j k • f (.inl k))=f (.inl (i,pt)):=by
      simp [w,dedicatedWeights47,j,ite_smul]
    rw [←lead,eq_neg_of_add_eq_zero_left (hr j)]
    exact (D j).neg_mem (recs j).1
  let u:(i:X)→U i:=fun i=>⟨_,hu i⟩
  have hz:mix43 U D' g u=0:=by
    funext j
    change (D (.inr j)).mkQ (∑ k:X×P,w (.inr j) k • f (.inl k))=0
    rw [eq_neg_of_add_eq_zero_left (hr (.inr j)),map_neg]
    have kill:(D (.inr j)).mkQ (∑ q:Q,f (.inr (.inr j,q)))=0:=
      (Submodule.Quotient.mk_eq_zero _).mpr (recs (.inr j)).1
    rw [kill,neg_zero]
  have uz:u=0:=hg (by rw [hz,map_zero])
  have dead (k:X×P):f (.inl k)=0:=congrFun (congrArg Subtype.val (congrFun uz k.1)) k.2
  rintro (k|⟨j,q⟩)
  · exact dead k
  have h:=hr j
  simp only [dead,smul_zero,Finset.sum_const_zero,zero_add] at h
  exact congrFun ((recs j).2 h) q

abbrev R1008 (n z p:ℕ):=(Cut49 n z×Fin p)⊕Cut49 n (z+1)
abbrev C1008 (m p n z:ℕ):=(Cut49 n z×Fin (m+1))⊕(R1008 n z p×Fin m)
def row1008 {n z p:ℕ}:R1008 n z p→Fin p⊕Unit:=
  Sum.elim (fun k=>.inl k.2) (fun _=>.inr ())
def own1008 {m p n z:ℕ}:C1008 m p n z→distinct47 m p :=
  Sum.elim (fun k=>.inl k.2) (fun k=>.inr (row1008 k.1,k.2))

omit [FiniteDimensional ℂ V] in
theorem signedSum1008 {n z:ℕ} (δ:Fin n→P) (J:Cut49 n (z+1)) (f:Cut49 n z×P→V) :
    (∑l,signed49 z δ J l • f l)=
      ∑i,sign49 i • f (face49 J i,δ (ord49 J i)):=by
  simp only [signed49,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]
end

variable {A B P Q R V : Type} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [DecidableEq P]
theorem probe1008 {t z p:ℕ} (pt:P) (δ:Fin (t+z)→P)
    (ι:V →ₗ[ℂ] (B→A→ℂ)) (inj:Function.Injective ι)
    (x:R→A→ℂ) (y:R→B→ℂ) (l:P→R) (r:Fin p⊕Unit→Q→R)
    (U:Submodule ℂ (P→V)) (D:Fin p⊕Unit→Submodule ℂ V)
    (dim:Module.finrank ℂ (V ⧸ D (.inr ()))=z+1)
    (source:∀ f:U, (∀ q,Nodal.Ann x y (l q) (ι (f.val q))) ∧ (∑ q,f.val q)=0 ∧
      ∀j,f.val pt∈D (.inl j))
    (target:∀ j,∀ z∈D j, ∃ f:Q→V,(∀ q,Nodal.Ann x y (r j q) (ι (f q))) ∧ (∑ q,f q)=z)
    (direct:GaleDirect (Sum.elim (fun k:Cut49 (t+z) z×P=>l k.2)
      (fun k:R1008 (t+z) z p×Q=>r (row1008 k.1) k.2))
      (gamma43 (dedicatedWeights47 pt (signed49 z δ))) x y) :
    Module.finrank ℂ U≤t ∧ ∀ u:U,u≠0 →
      D (.inr ())⊔Submodule.span ℂ (Set.range u.val)=⊤ := by
  let M:=D (.inr ())
  let F:=fun i=>read49 U M (δ i)
  have live:Function.Injective (border49 z F):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hz
    let G:=dedicatedWeights47 (p:=p) pt (signed49 z δ)
    let out (j:R1008 (t+z) z p):=∑k:Cut49 (t+z) z×P,G j k • (f k.1).val k.2
    have mem (j:R1008 (t+z) z p):out j∈D (row1008 j):=by
      rcases j with ⟨i,q⟩|J
      · have lead:out (.inl (i,q))=(f i).val pt:=by
          simp [out,G,dedicatedWeights47,ite_smul]
        rw [lead]
        exact (source (f i)).2.2 q
      apply (Submodule.Quotient.mk_eq_zero M).mp
      change M.mkQ (∑k:Cut49 (t+z) z×P,signed49 z δ J k • (f k.1).val k.2)=0
      rw [signedSum1008 δ J (fun k=>(f k.1).val k.2),map_sum]
      simp_rw [map_smul]
      exact congrFun hz J
    choose w ann sum using fun j=>target _ (-(out j)) ((D _).neg_mem (mem j))
    let v:(Cut49 (t+z) z×P)⊕(R1008 (t+z) z p×Q)→V:=
      Sum.elim (fun k=>(f k.1).val k.2) (fun k=>w k.1 k.2)
    have eq (j:Cut49 (t+z) z⊕R1008 (t+z) z p):(∑ k,gamma43 G j k • v k)=0:=by
      rw [Fintype.sum_sum_type]
      cases j with
      | inl i =>
        simp only [gamma43,zero_smul,Finset.sum_const_zero,add_zero,diag43]
        exact (source (f i)).2.1
      | inr j =>
        change out j+(∑ k:R1008 (t+z) z p×Q,(if k.1=j then (1:ℂ) else 0) • w k.1 k.2)=0
        rw [diag43 j (fun k:R1008 (t+z) z p×Q=>w k.1 k.2),sum,add_neg_cancel]
    have van (k:(Cut49 (t+z) z×P)⊕(R1008 (t+z) z p×Q)):ι (v k)=0:=by
      refine direct (fun k=>ι (v k)) ?_ ?_ k
      · rintro (⟨i,q⟩|⟨j,q⟩)
        · exact (source (f i)).1 q
        · exact ann j q
      · intro j b a
        have row:=congrFun (congrFun (congrArg ι (eq j)) b) a
        simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
          map_zero,Pi.zero_apply] using row
    funext i
    apply Subtype.ext
    funext q
    apply inj
    exact (van (.inl (i,q))).trans (map_zero ι).symm
  have high:finrank ℂ (V ⧸ M)=z+1:=dim
  refine ⟨borderRank49 F live high.le,?_⟩
  intro f nf
  have inc:Submodule.span ℂ (Set.range (fun i=>F i f)) ≤
        ((Submodule.span ℂ (Set.range f.val)).map M.mkQ):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨f.val (δ i),Submodule.subset_span (Set.mem_range_self _),rfl⟩
  have low:=(noLoss49 (by omega) F live f nf).trans (Submodule.finrank_mono inc)
  have total:=M.finrank_quotient_add_finrank
  change M⊔Submodule.span ℂ (Set.range f.val)=⊤
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [←relativeRank43]
  omega

end RectangularH3.U2Sector40
namespace RectangularH3.U2Sector40
open Module
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option maxRecDepth 120000
noncomputable section
theorem raw1008 {m d s u p n t z:ℕ} (sm:s≤m) (sp:0<s) (dt:d=s+p*s+t) (tp:0<t)
    (sz:s=z+1) (up:2≤u) (price:m*d+s≤(m-(t+z))*(d+u))
    (T:Fin n→Submodule ℂ (Fin (m*d+s)→ℂ))
    (rank:∀S:Finset (Fin n),Module.finrank ℂ ↑(S.sup T)=min (S.card*(d+u)) (m*d+s))
    (η:distinct47 m p ≃ Fin n) (pt:Fin (m+1))
    (δ:Fin (t+z)↪Fin (m+1)) (skip:∀i,δ i≠pt) :
    ∃ W:Fin n→Submodule ℂ (Fin (m*d+s)→ℂ),
      (∀i,W i≤T i) ∧ (∀i,Module.finrank ℂ (W i)=d) ∧
      ∀ f:C1008 m p (t+z) z→Fin (m*d+s)→ℂ,
      (∀i,f i∈W (η (own1008 i)))→
      (∀j,(∑i,gamma43 (dedicatedWeights47 pt (signed49 z δ)) j i • f i)=0)→∀i,f i=0:=by
  let l (i:Fin (m+1)):=η (.inl i)
  let r (j:Fin p⊕Unit) (i:Fin m):=η (.inr (j,i))
  have il:Function.Injective l:=fun _ _ h=>Sum.inl.inj (η.injective h)
  have ir (j):Function.Injective (r j):=
    fun _ _ h=>congrArg Prod.snd (Sum.inr.inj (η.injective h))
  have apart (j):∀i k,l i≠r j k:=fun _ _ h=>Sum.inl_ne_inr (η.injective h)
  have data (j):=pairShape47 T rank l (r j) il (ir j) (apart j)
  have dim:Module.finrank ℂ (Fin (m*d+s)→ℂ)=m*d+s:=by
    rw [Module.finrank_pi,Fintype.card_fin]
  obtain ⟨B,C,D,U,A,G,bi,br,ci,cr,dir,paid,read,cg,test⟩:=
    private1007 sm sp dt tp sz (by omega:2≤u) dim (T ∘ l) (fun j=>T ∘ r j)
      (fun j=>(data j).1) (fun j=>(data j).2) pt δ skip price
  let W (k:Fin n):=Sum.elim B (fun i=>C i.1 i.2) (η.symm k)
  have wl i:W (l i)=B i:=by dsimp only [W,l];rw [η.symm_apply_apply];rfl
  have wr j i:W (r j i)=C j i:=by dsimp only [W,r];rw [η.symm_apply_apply];rfl
  have inside (k):W k≤T k:=by
    obtain ⟨i|⟨j,i⟩,rfl⟩:=η.surjective k
    · rw [show η (.inl i)=l i from rfl,wl];exact bi i
    · rw [show η (.inr (j,i))=r j i from rfl,wr];exact ci j i
  have rk (k):Module.finrank ℂ (W k)=d:=by
    obtain ⟨i|⟨j,i⟩,rfl⟩:=η.surjective k
    · rw [show η (.inl i)=l i from rfl,wl];exact br i
    · rw [show η (.inr (j,i))=r j i from rfl,wr];exact cr j i
  refine ⟨W,inside,rk,?_⟩
  intro f hf rows
  let Y:=R1008 (t+z) z p
  let X:=Cut49 (t+z) z
  let P:=Fin (m+1)
  let Q:=Fin m
  let g:=dedicatedWeights47 (p:=p) pt (signed49 z δ)
  let w (j:Y) (q:Q):=f (.inr (j,q))
  have cw (j q):w j q∈C (row1008 j) q:=by rw [←wr];exact hf (.inr (j,q))
  have recs (j:Y):(∑k:X×P,g j k • f (.inl k))+(∑q:Q,w j q)=0:=by
    have eq:=rows (.inr j)
    rw [Fintype.sum_sum_type] at eq
    simpa only [gamma43,diag43] using eq
  have priv (i:X) (q:Fin p):f (.inl (i,pt))+(∑l,w (.inl (i,q)) l)=0:=by
    have h:=recs (.inl (i,q))
    simpa [g,dedicatedWeights47,ite_smul] using h
  have get (i:X):∃x:U,∀p,f (.inl (i,p))=A p x:=by
    refine read (fun p=>f (.inl (i,p))) ?_ ?_ ?_
    · intro q
      rw [←wl];exact hf (.inl (i,q))
    · have eq:=rows (.inl i)
      rw [Fintype.sum_sum_type] at eq
      simpa only [gamma43,zero_smul,Finset.sum_const_zero,add_zero,diag43] using eq
    intro q
    rw [eq_neg_of_add_eq_zero_left (priv i q)]
    exact (D q).neg_mem (paid q _ (cw (.inl (i,q))))
  choose x hx using get
  have kill:x=0:=by
    apply test
    rw [map_zero]
    funext J
    have clean:(∑k:X×P,signed49 z δ J k • f (.inl k))+(∑q:Q,w (.inr J) q)=0:=recs (.inr J)
    rw [signedSum1008 δ J (fun k=>f (.inl k))] at clean
    simp_rw [hx] at clean
    have last:G (∑q,w (.inr J) q)=0:=by
      rw [map_sum]
      exact Finset.sum_eq_zero (fun q _=>cg q _ (cw (.inr J) q))
    have key:=congrArg G clean
    rw [map_add,last,add_zero,map_zero,map_sum] at key
    simp_rw[map_smul] at key
    exact key
  have dead (i:X×P):f (.inl i)=0:=by
    rcases i with ⟨i,l⟩
    rw[hx,kill,Pi.zero_apply,map_zero]
  rintro (i|⟨j,q⟩)
  · exact dead i
  have h:=recs j
  simp only [dead,smul_zero,Finset.sum_const_zero,zero_add] at h
  exact dir (row1008 j) _ (cw j) h q


theorem seed1008 {a b r m p s d t z:ℕ} (a5:5≤a) (sm:s≤m) (sp:0<s)
    (dt:d=s+p*s+t) (tp:0<t) (sz:s=z+1) (small:d<b-a+2)
    (price:m*d+s≤(m-(t+z))*(d+(a-3)))
    (eq:m*d+s=L a b+d) (total:r+(m*d+s)=a*b)
    (width:(p+2)*m+1≤b) (pt:Fin (m+1))
    (δ:Fin (t+z)↪Fin (m+1)) (skip:∀i,δ i≠pt) (label:distinct47 m p ↪ Fin r) :
    Contact.Generic (fun node:Nodal.Vars (Fin a) (Fin b) (Fin r)→ℂ =>
      GaleDirect (fun i:C1008 m p (t+z) z=>label (own1008 i))
        (gamma43 (dedicatedWeights47 pt (signed49 z δ))) (Xat node) (Yat node)) := by
  let η:distinct47 m p ≃ Fin ((p+2)*m+1):=Fintype.equivFinOfCardEq (by
    simp only [distinct47,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    ring)
  let K:=η.symm.toEmbedding.trans label
  let rep:=fun i:C1008 m p (t+z) z=>η (own1008 i)
  obtain ⟨T,rank,carry⟩:=precut47 (J:=Cut49 (t+z) z⊕R1008 (t+z) z p)
    a5 (by omega) small eq total width K rep
  obtain ⟨W,inside,rk,ready⟩:=raw1008 sm sp dt tp sz (by omega:2≤a-3) price T rank η pt δ skip
  have actual:=carry W (gamma43 (dedicatedWeights47 pt (signed49 z δ))) inside rk ready
  have align:(fun i=>K (rep i))=(fun i=>label (own1008 i)):=by
    funext i
    change label (η.symm (η (own1008 i)))=_
    rw [η.symm_apply_apply]
  rw [align] at actual
  classical
  exact generic_gale _ _ actual

theorem global1008 {a b r m x n p y t z:ℕ} (yp:0<y) (cost:x*t≤y*(z+1))
    (ℓ:marks43 m x n ↪ Fin r) (η:allRec47 x p y ≃ Fin n) (pt:Fin (m+1))
    (δ:Fin (t+z)↪Fin (m+1))
    (bank:Contact.Generic (RegularBank43 a b (z+1) ℓ))
    (tests:∀i j,Contact.Generic (fun node:Nodal.Vars (Fin a) (Fin b) (Fin r)→ℂ =>
      GaleDirect (fun k:C1008 m p (t+z) z=>atPair47 ℓ η i j (own1008 k))
        (gamma43 (dedicatedWeights47 pt (signed49 z δ))) (Xat node) (Yat node))) :
    ∃ (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ)
      (Γ:Fin x⊕allRec47 x p y→(Fin x×Fin (m+1))⊕(allRec47 x p y×Fin m)→ℂ),
      GaleDirect (numbered47 ℓ η) Γ X Y:=by
  obtain ⟨node,⟨V,U,D,lift,src,tgt,read,dim⟩,pairs⟩:=
    (bank.and (Contact.generic_forall (fun i=>Contact.generic_forall (tests i)))).nonempty
  let B (i:Fin x) (l:Fin (m+1)):Set V:=
    {w | Nodal.Ann (Xat node) (Yat node) (ℓ (.inl (i,l))) w.val}
  let C (j:allRec47 x p y) (q:Fin m):Set V:=
    {w | Nodal.Ann (Xat node) (Yat node) (ℓ (.inr (η j,q))) w.val}
  let D' (j:allRec47 x p y):=D (η j)
  let S (i:Fin x):=U i ⊓ Submodule.comap (LinearMap.proj pt) (⨅ l:Fin p,D' (.inl (i,l)))
  have sense (i:Fin x) (f:Fin (m+1)→V):
      f∈S i ↔ ((∀q,f q∈B i q) ∧ (∑q,f q)=0) ∧ ∀l,f pt∈D' (.inl (i,l)):=by
    simp only [S,Submodule.mem_inf,Submodule.mem_comap,Submodule.mem_iInf,src]
    rfl
  have good (i:Fin x) (j:Fin y): Module.finrank ℂ (S i)≤t ∧
       ∀ u:S i,u≠0 → D' (.inr j)⊔Submodule.span ℂ (Set.range u.val)=⊤:=by
    have hg:=pairs i j
    let rj (l:Fin p⊕Unit) q:=ℓ (.inr (η (recBlock47 i j l),q))
    let Dj (l:Fin p⊕Unit):=D' (recBlock47 i j l)
    have align:(fun k:C1008 m p (t+z) z=>atPair47 ℓ η i j (own1008 k))=
        Sum.elim (fun k:Cut49 (t+z) z×Fin (m+1)=>ℓ (.inl (i,k.2)))
          (fun k:R1008 (t+z) z p×Fin m=>rj (row1008 k.1) k.2):=by
      funext k
      cases k <;> rfl
    rw [align] at hg
    apply probe1008 (t:=t) (z:=z) pt δ V.subtype V.subtype_injective (Xat node) (Yat node)
      (fun q=>ℓ (.inl (i,q))) rj (S i) Dj (dim _) _ _ hg
    · intro f
      have h:=(sense i _).mp f.property
      exact ⟨h.1.1,h.1.2,h.2⟩
    intro l
    exact read _
  obtain ⟨g,hg⟩:=mix1008 pt B C S D' (fun i f h z k=>(sense i f).mpr ⟨⟨h,z⟩,k⟩)
    (fun j=>tgt (η j)) (s:=z+1) (t:=t) (by simpa using cost)
    (fun i=>(good i ⟨0,yp⟩).1) (fun j=>(dim _).ge)
    (fun i f nf j=>(good i j).2 f nf)
  let Γ:=gamma43 (Q:=Fin m) (dedicatedWeights47 (p:=p) pt g)
  refine ⟨Xat node,Yat node,Γ,?_⟩
  intro F ann eq
  have mem (k):F k∈V:=by
    rcases k with t|⟨t,q⟩
    · exact lift (.inl t) _ (ann _)
    · exact lift (.inr (η t,q)) _ (ann _)
  let f k:V:=⟨F k,mem k⟩
  have vanish:=hg f (fun i q=>ann (.inl (i,q))) (fun j q=>ann (.inr (j,q)))
    (fun j=>liftZero43 V.subtype V.subtype_injective (Γ j) f (eq j))
  exact fun k=>congrArg Subtype.val (vanish k)

end
end RectangularH3.U2Sector40

open RectangularH3 RectangularH3.Gale RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 5000000
theorem pay1008 {r m h s p d t:ℕ} (tp:0<t) (hp:0<h) (dt:d=s+p*s+t)
    (short:h*m≤r) (bill:d*r≤(d*m+s)*h) :
    let x:=r-h*m
    let y:=h-(x+x*p)
    x+x*p+y=h ∧ 0<y ∧ x*t≤y*s:=by
  intro x y
  have n:x+h*m=r:=Nat.sub_add_cancel short
  have cap:x*d≤h*s:=by
    have raw:=congrArg (d*·) n
    nlinarith only [raw,bill]
  have cap':(x+x*p)*s+x*t≤h*s:=by rw [dt] at cap;nlinarith only [cap]
  have fit:x+x*p<h:=by
    by_contra! no
    have h0:=Nat.mul_le_mul_right s no
    have z:x=0:=by
      by_contra! n
      have hxt:=Nat.mul_pos (show 0<x by omega) tp
      omega
    rw [z,Nat.zero_mul] at no
    omega
  have all:x+x*p+y=h:=by dsimp only [y];omega
  exact ⟨all,by omega,by nlinarith only [cap',congrArg (·*s) all]⟩


theorem privateGrid1008 {a b c d p t z:ℕ} (st:Strict a b c) (a5:5≤a)
    (eq:deficit a b c=L a b+d) (tp:0<t)
    (sz:deficit a b c%d=z+1)
    (dt:d=deficit a b c%d+p*(deficit a b c%d)+t)
    (small:d<b-a+2) (sm:deficit a b c%d<deficit a b c/d)
    (fit:t+z≤deficit a b c/d)
    (price:deficit a b c≤(deficit a b c/d-(t+z))*(d+(a-3)))
    (width:(p+2)*(deficit a b c/d)+1≤b) :
    GridSpan a b c (expected a b c) := by
  let E:=deficit a b c
  let r:=expected a b c
  let h:=r-c
  let s:=E%d
  let m:=E/d
  change d=s+p*s+t at dt
  change s=z+1 at sz
  have sp:0<s:=by omega
  change s<m at sm
  change (p+2)*m+1≤b at width
  have dp:2≤d:=by omega
  have ab:=st.ordered₁
  have rp:0<r:=(strict_rank_range0143 st).1
  have total:r+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
  have size:d*m+s=E:=Nat.div_add_mod E d
  have val:m*d+s=E:=by rw [Nat.mul_comm];exact size
  have cover:s≤(a-3)*m:=by
    have lim:=Nat.mul_le_mul_right m (show 1≤a-3 by omega)
    omega
  have bill:d*r≤E*h:=by
    have raw:=(u2_original_rank_supplies_the_exact_physical_period_slack st (by omega) eq).2
    dsimp only [r,h,E]
    omega
  have cr:c<r:=by
    by_contra! no
    have hz:h=0:=Nat.sub_eq_zero_of_le no
    rw [hz,Nat.mul_zero] at bill
    exact (Nat.not_le.mpr (Nat.mul_pos (by omega:0<d) rp)) bill
  by_cases short:h*m≤r
  · let x:=r-h*m
    let y:=h-(x+x*p)
    have n:x+h*m=r:=Nat.sub_add_cancel short
    have hp:0<h:=Nat.sub_pos_of_lt cr
    obtain ⟨all,yp,cost⟩:=pay1008 tp hp dt short (by rw [size];exact bill)
    change x+x*p+y=h at all
    let η:allRec47 x p y ≃ Fin (h-x):=Fintype.equivFinOfCardEq (by
      simp only [allRec47,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      omega)
    obtain ⟨ℓ⟩:=roster47 (by omega:0<d) (by omega:s≤d) size bill short
    have direct:=firstRow47 st a5 eq dp small cover
    have bank:=actualBank47 (by omega:0<a) (by omega:0<b) (by omega:r≤a*b)
      (d:=d) (m:=m) (s:=s) eq val.symm sm direct ℓ
    have teq:m*d+s=L a b+d:=val.trans eq
    have tt:r+(m*d+s)=a*b:=by rw [val];exact total
    let pt:Fin (m+1):=0
    let δ:Fin (t+z)↪Fin (m+1):=(Fin.castLEEmb fit).trans pt.succAboveEmb
    have skip (i):δ i≠pt:=pt.succAbove_ne _
    have ready:Contact.Generic (RegularBank43 a b (z+1) ℓ):=by rw[←sz];exact bank
    have pay:x*t≤y*(z+1):=by rw[←sz];exact cost
    obtain ⟨X,Y,Γ,result⟩:=global1008 (t:=t) (z:=z) yp pay ℓ η pt δ ready
      (fun i j=>seed1008 a5 sm.le sp dt tp sz small
        (by rw[val];exact price) teq tt width pt δ skip (atPair47 ℓ η i j))
    apply completeGale43 cr _ _ (numbered47 ℓ η) Γ X Y result
    · simp only [allRec47,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      nlinarith only [n,congrArg (·*m) all]
    · simp only [allRec47,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      change x+(x*p+y)=h
      omega
  have bound:E≤2*b:=by
    change E=L a b+d at eq
    unfold L at eq
    omega
  have fit:d*m≤1*E:=by omega
  have paid:1*r≤m*h:=by rw [Nat.mul_comm m h];omega
  have mw:=Nat.mul_le_mul_right m (show 1≤p+2 by omega)
  exact ratio42 st a5 eq dp bound (by decide:0<1) (by omega:m≤b) fit cover paid
#print axioms privateGrid1008
end RectangularH3.U2Sector40

namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem case54_25817:GridSpan 8 25817 180282 180659:=by
  have st:Strict 8 25817 180282:=by constructor <;> decide +kernel
  have out:=privateGrid1008 (d:=54) (p:=3) (t:=10) (z:=10) st
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact out

theorem case54_25837:GridSpan 8 25837 180422 180799:=by
  have st:Strict 8 25837 180422:=by constructor <;> decide +kernel
  have out:=movingGrid1005 (d:=54) (k:=1) (t:=23) (z:=7) st
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact out

theorem case54_25841:GridSpan 8 25841 180450 180827:=by
  have st:Strict 8 25841 180450:=by constructor <;> decide +kernel
  have out:=movingGrid1005 (d:=54) (k:=1) (t:=19) (z:=15) st
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact out
end RectangularH3.U2Sector40
