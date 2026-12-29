import Root49
import Install999
import Reserve1000
open RectangularH3 RectangularH3.Gale
namespace RectangularH3.U2Sector40
open Module
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

/-- On a single sender/receiver pair impose the signed cofactor test by moving
the sender instead of prescribing an arbitrary quotient on the receiver. -/
theorem seed1001 {a b r m k d s t z:ℕ} (a5:5≤a) (sm:s<m) (tp:2≤t)
    (dt:d=s+t) (sk:s=k*t+(z+1)) (_kt:k+(t+z)≤m) (empty:k=0)
    (supply:m*d+s≤(m+1-(t+z))*(d+(a-3)))
    (small:d<b-a+2) (eq:m*d+s=L a b+d) (total:r+(m*d+s)=a*b)
    (width:(k+2)*m+k+1≤b) (pt:Fin (m+1)) (j:Fin (t+z)↪Fin (m+1))
    (label:labels48 k (Fin (m+1)) (Fin m)↪Fin r) :
    Contact.Generic (fun node:Nodal.Vars (Fin a) (Fin b) (Fin r)→ℂ =>
      GaleDirect (fun i:cols49 (t+z) z k (Fin (m+1)) (Fin m)=>label (owner49 i))
        (gamma43 (duo48 pt (signed49 z j))) (Xat node) (Yat node)) := by
  classical
  subst k
  have sz:s=z+1:=by omega
  clear sk
  subst s
  let s:=z+1
  let P:=Fin (m+1)
  let Q:=Fin m
  let I:=cols49 (t+z) z 0 P Q
  let N:=labels48 0 P Q
  let n:=(0+2)*m+0+1
  let η:N≃Fin n:=Fintype.equivFinOfCardEq (by
    simp only [N,labels48,P,Q,n,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    ring)
  let K:=η.symm.toEmbedding.trans label
  let rep:I→Fin n:=fun i=>η (owner49 i)
  obtain ⟨T,rank,carry⟩:=precut47 (J:=send48 (Cut49 (t+z) (z+1)) 0 (Cut49 (t+z) z)⊕Cut49 (t+z) (z+1)) a5
    (by omega) small eq total width K rep
  let V:=Fin (m*d+s)→ℂ
  let l (x:(Fin 0⊕Unit)×P):=η (.inl x)
  let u (q:Q):=η (.inr q)
  have il:Function.Injective l:=fun _ _ h=>Sum.inl.inj (η.injective h)
  have iu:Function.Injective u:=fun _ _ h=>Sum.inr.inj (η.injective h)
  have dim:finrank ℂ V=m*d+s:=by rw [finrank_pi,Fintype.card_fin]
  have shape (J:Finset Q):finrank ℂ ↥(J.sup (T ∘ u))=min (m*d+s) (J.card*(d+(a-3))):=by
    rw [←Finset.sup_image J u T,rank,Finset.card_image_of_injective _ iu,min_comm]
  have uniform (J:Finset Q) (S:Finset ((Fin 0⊕Unit)×P)):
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

  let e:P→(Fin 0⊕Unit)×P:=fun p=>(.inr (),p)
  let T':=T ∘ l ∘ e
  have ie:Function.Injective e:=fun _ _ h=>congrArg Prod.snd h
  have both (J:Finset Q) (S:Finset P):
      min (m*d+s) (J.card*(d+(a-3))+S.card*(d+(a-3)))≤
        finrank ℂ ↥(J.sup (T ∘ u) ⊔ S.sup T'):=by
    have h:=uniform J (S.image e)
    rw[Finset.card_image_of_injective _ ie,Finset.sup_image] at h
    exact h
  obtain ⟨C,G,ci,cr,dir,cg,full⟩:=reserve1000 (show 0<s by omega) (show s≤d by omega)
    (show d≤d+(a-3) by omega) dim T' (T ∘ u) both
  obtain ⟨B₀,U,sub,rk,rankU,src,nz,_⟩:=coupled48 sm.le (by omega) dt (T ∘ l) (T ∘ u) dim
    (by omega) shape uniform
  let v:Fin 0⊕Unit:=.inr ()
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
  obtain ⟨B,A,bi,br,read,test⟩:=localCut
  let W (x:Fin n):=Sum.elim (fun p:(Fin 0⊕Unit)×P=>B p.2) C (η.symm x)
  have wl i p:W (l (i,p))=B p:=by dsimp only [W,l];rw [η.symm_apply_apply];rfl
  have wr q:W (u q)=C q:=by dsimp only [W,u];rw [η.symm_apply_apply];rfl
  have inside (z):W z≤T z:=by
    obtain ⟨⟨(i|⟨⟩),p⟩|q,rfl⟩:=η.surjective z
    · exact Fin.elim0 i
    · rw [show η (.inl (.inr (),p))=l (.inr (),p) from rfl,wl];exact bi p
    rw [show η (.inr q)=u q from rfl,wr];exact ci q
  have rk' (z):finrank ℂ (W z)=d:=by
    obtain ⟨⟨i,p⟩|q,rfl⟩:=η.surjective z
    · rw [show η (.inl (i,p))=l (i,p) from rfl,wl];exact br p
    rw [show η (.inr q)=u q from rfl,wr];exact cr q
  let Γ:send48 (Cut49 (t+z) (z+1)) 0 (Cut49 (t+z) z)⊕Cut49 (t+z) (z+1)→I→ℂ:=
    gamma43 (duo48 pt (signed49 z j))
  have pass (f:I→V) (hf:∀i,f i∈W (rep i)) (row:∀l,(∑i,Γ l i • f i)=0):∀i,f i=0:=by
    obtain ⟨send,recv⟩:=(rows49 pt j f).mp row
    have get (K:Cut49 (t+z) z):∃x:U v,∀p,f (.inl (.inr K,p))=A p x:=by
      refine read (fun p=>f (.inl (.inr K,p))) ?_ (send (.inr K))
      intro p
      rw[←wl (.inr ())]
      exact hf (.inl (.inr K,p))
    choose x hx using get
    let w (J:Cut49 (t+z) (z+1)) (q:Fin m):=f (.inr (J,q))
    have cw (J q):w J q∈C q:=by rw [←wr];exact hf (.inr (J,q))
    have clean (J:Cut49 (t+z) (z+1)):
        (∑i,sign49 i • A (j (ord49 J i)) (x (face49 J i))) + (∑q,w J q)=0:=by
      have h:=recv J
      rw [Fintype.sum_empty,zero_add] at h
      simp_rw[hx] at h
      exact h
    have kill:x=0:=by
      apply test
      rw [map_zero]
      funext J
      have last:G (∑q,w J q)=0:=by
        rw [map_sum]
        exact Finset.sum_eq_zero (fun q _=>cg q _ (cw J q))
      have key:=congrArg G (clean J)
      rw [map_add,last,add_zero,map_zero,map_sum] at key
      simp_rw [map_smul] at key
      exact key
    have dead (J):∀q,w J q=0:=by
      apply dir _ (cw J)
      simpa only [kill,Pi.zero_apply,map_zero,smul_zero,Finset.sum_const_zero,
        zero_add] using clean J
    rintro (⟨⟨_J,i⟩|K,p⟩|⟨J,q⟩)
    · exact Fin.elim0 i
    · rw[hx,kill,Pi.zero_apply,map_zero]
    exact dead J q
  have actual:=carry W Γ inside rk' pass
  have align:(fun i=>K (rep i))=(fun i:I=>label (owner49 i)):=by
    funext i
    change label (η.symm (η (owner49 i)))=_
    rw [η.symm_apply_apply]
  rw [align] at actual
  exact generic_gale _ _ actual
#print axioms seed1001
end RectangularH3.U2Sector40

open RectangularH3 RectangularH3.Gale RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.U2Sector40
set_option maxHeartbeats 4000000

theorem movingGrid1001 {a b c d k t z:ℕ} (st:Strict a b c) (a5:5≤a)
    (eq:deficit a b c=L a b+d)
    (tp:2≤t) (dt:d=deficit a b c%d+t) (sk:deficit a b c%d=k*t+(z+1))
    (small:d<b-a+2) (sm:deficit a b c%d<deficit a b c/d)
    (kt:k+(t+z)≤deficit a b c/d) (empty:k=0)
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
    (fun i q=>seed1001 a5 sm tp dt sk kt empty (by rw [val];exact supply) small teq tt width 0 j (local48 ℓ η i q))
  apply completeGale43 cr _ _ (mark48 ℓ η) Γ X Y result
  · simp only [cols48,send48,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [split]
    nlinarith only [n,congrArg (·*m) rows]
  simp only [senders48,send48,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact (congrArg (·+y) split).trans rows
#print axioms movingGrid1001

end RectangularH3.U2Sector40
