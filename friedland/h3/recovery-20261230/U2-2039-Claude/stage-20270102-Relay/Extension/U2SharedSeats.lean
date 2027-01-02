import U2TiedFeed
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset Submodule RectangularH3.DuetU2
noncomputable section
set_option maxHeartbeats 9200000
set_option maxRecDepth 34000
set_option Elab.async false
variable {a K l m P h Q h' s z : ℕ} {J : Type} (u : Relay.Plan a) (g : Fin a)

def SharedLocal (k l : ℕ) : Prop :=
  ∃ (D : Matrix u.Point (Fin k) ℂ) (T : Matrix u.Point u.Point ℂ)
    (Z : u.Point → Fin l → ℂ) (x y : u.Point → ℂ),
    (∀ i, u.blk i=g → ∀ j, D i j=0) ∧ (∀ h, u.target h=g → ∀ j, (u.sources*D) h j=0) ∧
    (∀ h : u.Major, u.twin h≠h.val → ∀ j, (u.sources * D) h.val j + (u.sources * D) (u.twin h) j=0) ∧
    Sparse183 u.blk u.tag T ∧ (∀ i, i∈zset193 u.blk next59 g → Z i=0) ∧
    Glue.Distinct u.blk u.tag x ∧
    short191 u.blk u.tag A B x y u.pt u.p u.q u.toG g (move183 T D) Z T=⊤

namespace Seats
variable {u : Relay.Plan a} {g : Fin a} (c : u.Seats g P h Q h' s z J)

include c in
theorem allocShared (left : Fin P → Fin K → ℂ) (right : Fin Q → Fin K → ℂ)
    (extra : Extra91 s z → Fin K → ℂ) (y : u.Point → Fin K → ℂ) (R : J → Fin K → ℂ)
    (ok : ∀j,R j∈allowed96 y (c.slots j)) :
    ∃ S H : u.Point → Fin K → ℂ,
      (∀i,u.joint g S H (c.e i)=left i) ∧ (∀i,u.joint g S H (c.f i)=right i) ∧
      (∀i,u.joint g S H (c.mark i)=extra i ∨
        ∃ k,u.toG k=g ∧ u.pt k=c.mark i ∧ u.joint g S H (u.q k)-u.joint g S H (u.p k)=extra i) ∧
      (∀j,R j∈avail201 u.blk u.tag (u.joint g S H) (c.ord j)) := by
  obtain ⟨v,ord,_⟩ := patch106 (V:=fun _ => Fin K → ℂ) c.ord R (fun _ => 0)
  let b := fun x => if u.tag x=2 then v x else y x
  obtain ⟨z0,ze,zf,bak⟩ := fill206 c.e c.f c.diff left right b
  obtain ⟨t,hit,pre⟩ := patch106 (V:=fun _ => Fin K → ℂ) c.dest extra (Sum.elim z0 (fun _ => 0))
  let S := fun x => t (.inl x)
  let H := fun x => t (.inr x)
  have keep (x : u.Point) (hn : u.tag x≠2) : S x=z0 x := pre (.inl x) (c.reserve x hn)
  refine ⟨S,H,fun i=>?_,fun i=>?_,fun i=>?_,fun j=>?_⟩
  · rw [u.joint_keep g S H _ ⟨c.one.clear i,.inr (c.one.send i)⟩,keep _ (c.one.norm i),ze]
  · rw [u.joint_keep g S H _ ⟨c.two.clear i,.inr (c.two.send i)⟩,keep _ (c.two.norm i),zf]
  · have tv := hit i
    rcases c.mode i with a|⟨k,d,p,e⟩
    · rw [a] at tv
      exact .inl ((u.joint_keep g S H _ ⟨c.safe i,.inl (u.marked_pad (c.star i))⟩).trans tv)
    rw [e] at tv
    exact .inr ⟨k,d,p,(u.joint_gap g S H k (p.symm ▸ c.star i) d).trans tv⟩
  by_cases tag : u.tag (c.ord j)=2
  · refine subset_span ⟨c.ord j,⟨rfl,rfl⟩,?_⟩
    have no : ∀i,c.dest i≠.inl (c.ord j) := by
      intro i
      rcases c.mode i with e|⟨k,_,_,e⟩
      · rw [e];exact fun h => c.offS i j (Sum.inl.inj h).symm
      rw [e];simp
    rw [u.joint_keep g S H _ ⟨c.ext j,.inl (u.marked_pad tag)⟩,show S (c.ord j)=z0 (c.ord j) from pre _ no,
      bak _ (fun i => Ne.symm (c.offL i j)) (fun i => Ne.symm (c.offR i j))]
    simp [b,tag,ord]
  have inc : allowed96 y (c.slots j)≤avail201 u.blk u.tag (u.joint g S H) (c.ord j) := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨blk,tt,pad⟩ := c.reach j tag x hx
    have live : u.live g x := by unfold live;rw [←blk];exact c.ext j
    have ne : u.tag x≠2 := fun h => tag (tt.trans h)
    have l (i) : c.e i≠x := by
      intro eq
      obtain ⟨j',ej⟩ := c.one.all i (c.ord j) (eq ▸ blk.symm) (eq ▸ tt.symm)
      exact c.offL _ _ ej.symm
    have r (i) : c.f i≠x := by
      intro eq
      obtain ⟨j',ej⟩ := c.two.all i (c.ord j) (eq ▸ blk.symm) (eq ▸ tt.symm)
      exact c.offR _ _ ej.symm
    refine subset_span ⟨x,⟨blk,tt⟩,?_⟩
    rw [u.joint_keep g S H _ ⟨live,.inl pad⟩,keep _ ne,bak _ l r]
    simp [b,ne]
  exact inc (ok j)

theorem shared_full [Fintype J]
    (U : Pack77 P h K (m+2) ℂ) (V : Pack77 Q h' K (m+2) ℂ)
    (extra : Extra91 s z → Fin K → ℂ) (y : u.Point → Fin K → ℂ)
    (R : J → Fin K → ℂ) (T : J → Fin (m+2) → ℂ)
    (hu : U.Proper) (hv : V.Proper) (ok : ∀ j, R j ∈ allowed96 y (c.slots j))
    (top : added91 U V extra ⊔ span ℂ (Set.range (fun j => tensor (R j) (T j))) = ⊤) :
    u.SharedLocal g K (m+2) := by
  obtain ⟨L,nl,rl⟩ := complete102 c.d U.W hu.2
  obtain ⟨N,nn,rn⟩ := complete102 c.d' V.W hv.2
  obtain ⟨C,sp,nz,ce,cf,bak⟩ := combine207 u.blk u.tag c.e c.f c.diff c.one.uniform c.two.uniform L N nl nn
  obtain ⟨S,H,ye,yf,ys,allow⟩ := c.allocShared (demand209 L U) (demand209 N V) extra y R ok
  let D := u.joint g S H
  obtain ⟨Z,ze,zf,zs,z0⟩ := c.third U.z V.z
  obtain ⟨x,xe,xf,dist⟩ := slopes208 u.blk u.tag c.e c.f c.diff c.one.all c.two.all U.s V.s hu.1 hv.1
  obtain ⟨v,ve,vf,_⟩ := fill206 c.e c.f c.diff U.v V.v (fun _=>0)
  obtain ⟨M,sp',nz',hit,eq⟩ := alter201 C sp nz D c.ord R T _ allow top
  obtain ⟨W,hw,ew⟩ := patch106 (V:=fun _ => Fin (m+2) → ℂ) c.ord T Z
  refine ⟨D,M,W,x,v,fun i e j => congrFun (u.joint_nul g S H i e) j,u.exchange_inc g _ (u.incoming g S H),u.shared_zero g _,sp',?_,dist,?_⟩
  · intro i hv
    have no (j) : c.ord j≠i := by
      intro e
      subst i
      exact hv.elim (c.ext j).1 (c.ext j).2
    exact (ew _ no).trans (z0 _ hv)
  have fit : Fits199 u.blk u.tag A B x v u.pt u.p u.q u.toG g D W M U V extra
      (fun j => move183 M D (c.ord j)) T := by
    refine ⟨⟨c.e,c.e ∘ c.d,?_⟩,⟨c.f,c.f ∘ c.d',?_⟩,?_,fun j=>⟨c.ord j,rfl,hw j⟩⟩
    · exact (c.one.install nl rl ce xe ve ze ye).change
        (fun i=>eq _ (c.offL i)) (fun i=>ew _ (c.offL i))
    · exact (c.two.install nn rn cf xf vf zf yf).change
        (fun i=>eq _ (c.offR i)) (fun i=>ew _ (c.offR i))
    intro i
    have z := (ew _ (c.offS i)).trans (zs i)
    rcases ys i with b|⟨k,d,p,b⟩
    · have l : ∀j,c.e j≠c.mark i := fun j e => c.one.norm j (by rw [e,c.star])
      have r : ∀j,c.f j≠c.mark i := fun j e => c.two.norm j (by rw [e,c.star])
      have row := (eq _ (c.offS i)).trans (bak _ l r)
      refine .inl ⟨c.mark i,?_,z⟩
      simp only [move183,row]
      rw [Finset.sum_eq_single (c.mark i)]
      · simpa [D] using b
      · intro j _ ne; simp [ne]
      simp
    have tag : u.tag (u.pt k)=2 := p.symm ▸ c.star i
    refine .inr ⟨k,d,tag,?_,rfl,rfl,b,p.symm ▸ z⟩
    unfold pt at tag
    rw [toG,if_pos tag] at d
    change g=A k.1.1 ∨ g=B k.1.1
    split at d <;> simp [←d]
  exact fit.full sp' nz' hit


#print axioms shared_full
end Seats
end
end RectangularH3.U2Jan.Relay.Plan
