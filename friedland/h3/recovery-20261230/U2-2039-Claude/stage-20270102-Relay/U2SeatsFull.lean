import U2Seats
namespace RectangularH3.U2Jan.Relay.Plan.Seats
open Compact Finset Submodule RectangularH3.DuetU2
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {a K m P h Q h' s z : ℕ} {J : Type} {u : Relay.Plan a} {g : Fin a}
    (c : u.Seats g P h Q h' s z J)

theorem third (left : Fin P → Fin (m+2) → ℂ) (right : Fin Q → Fin (m+2) → ℂ) :
    ∃ Z : u.Point → Fin (m+2) → ℂ,
     (∀i,Z (c.e i)=left i) ∧ (∀i,Z (c.f i)=right i) ∧
     (∀i,Z (c.mark i)=Pi.single (dir91 m i) 1) ∧ (∀x,x∈zset193 u.blk next59 g → Z x=0) := by
  classical
  have same (i j) (e : c.mark i=c.mark j) : dir91 m i=dir91 m j := by
    have lr := c.agree _ _ e
    cases i <;> cases j <;> simp [dir91] at *
  let base : u.Point → Fin (m+2) → ℂ := fun x => if h : ∃i,c.mark i=x then Pi.single (dir91 m h.choose) (1:ℂ) else 0
  obtain ⟨Z,a1,a2,keep⟩ := fill206 c.e c.f c.diff left right base
  refine ⟨Z,a1,a2,fun i=>?_,fun x hv=>?_⟩
  · have l : ∀j,c.e j≠c.mark i := fun j e => c.one.norm j (by rw [e,c.star])
    have r : ∀j,c.f j≠c.mark i := fun j e => c.two.norm j (by rw [e,c.star])
    have has : ∃j,c.mark j=c.mark i := ⟨i,rfl⟩
    rw [keep _ l r]
    unfold base
    rw [dif_pos has,same _ i has.choose_spec]
  have l : ∀j,c.e j≠x := by
    rintro j rfl
    exact hv.elim (c.one.clear j).1 (c.one.clear j).2
  have r : ∀j,c.f j≠x := by
    rintro j rfl
    exact hv.elim (c.two.clear j).1 (c.two.clear j).2
  have no : ¬∃i,c.mark i=x := by
    rintro ⟨i,rfl⟩
    exact hv.elim (c.safe i).1 (c.safe i).2
  rw [keep _ l r]
  exact dif_neg no

theorem local_full [Fintype J]
    (U : Pack77 P h K (m+2) ℂ) (V : Pack77 Q h' K (m+2) ℂ)
    (extra : Extra91 s z → Fin K → ℂ) (y : u.Point → Fin K → ℂ)
    (R : J → Fin K → ℂ) (T : J → Fin (m+2) → ℂ)
    (hu : U.Proper) (hv : V.Proper) (ok : ∀ j, R j ∈ allowed96 y (c.slots j))
    (top : added91 U V extra ⊔ span ℂ (Set.range (fun j => tensor (R j) (T j))) = ⊤) :
    u.Local g K (m+2) := by
  obtain ⟨L,nl,rl⟩ := complete102 c.d U.W hu.2
  obtain ⟨N,nn,rn⟩ := complete102 c.d' V.W hv.2
  obtain ⟨C,sp,nz,ce,cf,bak⟩ := combine207 u.blk u.tag c.e c.f c.diff c.one.uniform c.two.uniform L N nl nn
  obtain ⟨S,H,ye,yf,ys,allow⟩ := c.alloc (demand209 L U) (demand209 N V) extra y R ok
  let D := u.feed g S H
  obtain ⟨Z,ze,zf,zs,z0⟩ := c.third U.z V.z
  obtain ⟨x,xe,xf,dist⟩ := slopes208 u.blk u.tag c.e c.f c.diff c.one.all c.two.all U.s V.s hu.1 hv.1
  obtain ⟨v,ve,vf,_⟩ := fill206 c.e c.f c.diff U.v V.v (fun _=>0)
  obtain ⟨M,sp',nz',hit,eq⟩ := alter201 C sp nz D c.ord R T _ allow top
  obtain ⟨W,hw,ew⟩ := patch106 (V:=fun _ => Fin (m+2) → ℂ) c.ord T Z
  refine ⟨D,M,W,x,v,fun i e j => congrFun (u.nul g S H i e) j,u.incoming g S H,sp',?_,dist,?_⟩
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

#print axioms third
#print axioms local_full
end
end RectangularH3.U2Jan.Relay.Plan.Seats
