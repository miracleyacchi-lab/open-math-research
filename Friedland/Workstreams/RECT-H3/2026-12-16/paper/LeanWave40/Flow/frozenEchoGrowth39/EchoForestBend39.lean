import EchoForestSeed39

/-! All algebraic and geometric insertion premises from the old,
fixed seed. The number T of inserted columns per cut is arbitrary
once the owner phases can be indexed injectively. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y : Type} {q Q T : ℕ} [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    {d : Cut q} {B : Frame R E K q} {holes : Y → E × K} {c : K}
    {touch : Bool → K} {index : R → ZMod T}
    (extent : Q=q+2*T) (S : Seed d B holes c touch)
include S

theorem Seed.bend (hi : Function.Injective index) :
    Insert B (extendFrame d B touch index extent) holes c touch index := by
  have I := S.widen index extent
  refine ⟨hi,?_,S.away,?_,?_,?_,I.keep,?_,?_⟩
  · intro f e active
    exact S.miss f e (touch f) active (S.hits f)
  · intro m e k a
    change d.extend extent (B.v m) (d.place T (B.U e)+d.place T (B.C k))*B.w m k*B.x m e=_
    rw [d.straight extent (S.freeSum e k a),d.extend_old extent]
    rfl
  · intro m i k
    unfold Frame.value
    rw [S.labels index extent]
    exact congrArg (fun z => z*B.w m k) ((S.middle i m).old extent (B.C k))
  · intro m i f z
    unfold Frame.value
    rw [S.labels index extent]
    change d.extend extent (B.v m) (d.place T (label B.p B.U (.inl i))+d.bead (f,z))*
      (B.w m (touch f)*ph (index m) z)=_
    rw [(S.middle i m).new extent,S.hits,mul_assoc]
  · intro f z
    rw [S.hits]
    exact I.before (d.compares extent f z)
      (fun r e k a => ⟨S.miss f e k a,S.finish f r e k a⟩)
  apply I.gaps
  rintro ⟨f,z⟩ h
  exact d.apart extent f z h

#print axioms Seed.bend
end
end RectangularH3.Wide29.Forest39
