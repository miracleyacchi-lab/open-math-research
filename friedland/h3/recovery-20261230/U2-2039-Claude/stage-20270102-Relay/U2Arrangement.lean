import U2Ordinary
namespace RectangularH3.U2Jan.Relay.Plan
open Compact Finset
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {a P Q s z : ℕ} (u : Relay.Plan a) (i j g : Fin a)

theorem arrange (ne : i≠j) (ig : A i=g) (jg : B j=g)
    (ca : (u.bin i 0).card=P) (cb : (u.bin j 1).card=Q)
    (ma : u.Marks i g s) (mb : u.Marks j g z) :
    ∃ c : u.Seats g P (u.h i) Q (u.h j) s z ↥(u.plain i j g),
      c.slots=fun x=>u.binSlots x.val := by
  obtain ⟨e,d,one,info⟩ := u.side i false ca
  obtain ⟨f,d',two,info'⟩ := u.side j true cb
  have clearA := u.clear_send i false
  have clearB := u.clear_send j true
  rw [show send i (tone false)=g from ig] at one clearA
  rw [show send j (tone true)=g from jg] at two clearB
  let dest : Extra91 s z → u.Point ⊕ u.Point := Sum.elim ma.dest mb.dest
  let mark : Extra91 s z → u.Point := Sum.elim ma.mark mb.mark
  have inj : Function.Injective dest := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (ma.dest.injective h)
    · exact (ne ((ma.loc x).symm.trans ((congrArg u.origin h).trans (mb.loc y)))).elim
    · exact (ne ((ma.loc y).symm.trans ((congrArg u.origin h.symm).trans (mb.loc x)))).elim
    exact congrArg Sum.inr (mb.dest.injective h)
  refine ⟨⟨e,f,d,d',one,two,?_,mark,⟨dest,inj⟩,?_,?_,?_,?_,u.entry i j g,?_,?_,?_,
    u.stay i j g,fun x=>u.binSlots x.val,fun x=>u.available x.val⟩,rfl⟩
  · exact fun x y h => ne ((info x).1.symm.trans ((congrArg u.blk h).trans (info' y).1))
  · rintro (x|x)
    · exact ma.star x
    exact mb.star x
  · rintro (x|x)
    · change u.live g (ma.mark x)
      unfold live;rw [ma.group];exact clearA
    change u.live g (mb.mark x)
    unfold live;rw [mb.group];exact clearB
  · rintro (x|x) (y|y) h
    · rfl
    · exact (ne ((ma.group x).symm.trans ((congrArg u.blk h).trans (mb.group y)))).elim
    · exact (ne ((ma.group y).symm.trans ((congrArg u.blk h.symm).trans (mb.group x)))).elim
    rfl
  · rintro (x|x)
    · exact ma.mode x
    exact mb.mode x
  · exact fun x y => u.apart i j g y _ (.inl ⟨(info x).1,.inl (info x).2⟩)
  · exact fun x y => u.apart i j g y _ (.inr ⟨(info' x).1,.inl (info' x).2⟩)
  rintro (x|x) y
  · exact u.apart i j g y _ (.inl ⟨ma.group x,.inr (ma.star x)⟩)
  exact u.apart i j g y _ (.inr ⟨mb.group x,.inr (mb.star x)⟩)

#print axioms arrange
end
end RectangularH3.U2Jan.Relay.Plan
