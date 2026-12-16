import EchoForestWatch39
import EchoForestFlat39

/-! Everything needed of the old geometry is independent of the two
new run lengths. Nonunit entry checks replace estimated safety
margins. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y : Type} {q Q T : ℕ}
    (d : Cut q) (B : Frame R E K q)
    (holes : Y → E × K) (c : K) (touch : Bool → K)

structure Seed : Prop where
  start : 1<d.l
  step : ∀ r, d.Compatible (B.p r) 1 (B.p r+1) 0
  middle : ∀ i m, d.Flat (label B.p B.U (.inl i)) (B.v m)
  freeSum : ∀ e k, free holes e k → d.Compatible (B.U e) (B.C k) (B.U e+B.C k) 0
  freeEnd : ∀ r e k, free holes e k → d.Compatible (B.U e) (B.C k) (B.p r) (B.stop r e k)
  hits : ∀ f, B.C (touch f)=d.seam f
  away : ∀ f, touch f≠c
  miss : ∀ f e k, free holes e k → B.C k≠d.seam f
  finish : ∀ f r e k, free holes e k → B.stop r e k≠d.seam f

variable [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    (index : R → ZMod T) (extent : Q=q+2*T)

def extendFrame : Frame R E (Expanded K Bool T) Q where
  p := fun r => d.place T (B.p r)
  U := fun e => d.place T (B.U e)
  C := d.join B.C
  x := B.x
  v := fun m => d.extend extent (B.v m)
  w := fun m => Sum.elim (B.w m) (fun z => B.w m (touch z.1)*ph (index m) z.2)

variable {d B holes c touch}
    (S : Seed d B holes c touch)
include S

theorem Seed.labels (i : Row R E) :
    label (extendFrame d B touch index extent).p (extendFrame d B touch index extent).U i=
      d.place T (label B.p B.U i) := by
  rcases i with ⟨r,t⟩|e
  · cases t
    · rfl
    have a := d.straight extent (S.step r)
    rw [d.place_one S.start] at a
    exact a
  rfl

theorem Seed.widen :
    Widen B (extendFrame d B touch index extent) holes (d.place T) := by
  refine ⟨d.ordered extent,fun _ => rfl,?_⟩
  intro r e k free'
  have t := d.affine extent (S.freeEnd r e k free')
  change (d.place T (B.U e) : ZMod Q)-d.place T (B.p r)+d.place T (B.C k)=_
  rw [sub_add_eq_add_sub,t,add_sub_cancel_left]

#print axioms Seed.labels
#print axioms Seed.widen
end
end RectangularH3.Wide29.Forest39
