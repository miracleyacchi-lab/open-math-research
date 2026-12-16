import EchoForestBend39
import EchoForestSingle39

/-! The boundary tests still meet every character and use nonzero
costs on the actual inserted chart. No old positions are merged. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y : Type} {q Q T : ℕ} [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    {d : Cut q} {B : Frame R E K q} {holes : Y → E × K} {c : K}
    {touch : Bool → K} {r₀ : R}
    (extent : Q=q+2*T)

theorem Seed.covers (index : R → ZMod T)
    (S : Seed d B holes c touch) (hp : B.p r₀=0) (hc : B.C c=0)
    (h : Covers (label B.p B.U) B.C (low r₀) c) :
    Covers (label (extendFrame d B touch index extent).p (extendFrame d B touch index extent).U)
      (extendFrame d B touch index extent).C (low r₀) (.inl c) := by
  have e : label B.p B.U (low r₀)=0 := hp
  intro H
  obtain ⟨z,u⟩ := (d.index extent).surjective H
  rcases z with h'|z
  · change d.place T h'=H at u
    rcases h h' with ⟨i,ne,g⟩|⟨k,ne,g⟩
    · left
      refine ⟨i,ne,?_⟩
      rw [S.labels index extent]
      change (d.place T (label B.p B.U i) : ZMod Q)+d.place T (B.C c)=H
      rw [hc,d.place_zero,add_zero]
      rw [hc,add_zero] at g
      rwa [g]
    right
    refine ⟨.inl k,fun t => ne (Sum.inl.inj t),?_⟩
    rw [S.labels index extent,e,d.place_zero,zero_add]
    rw [e,zero_add] at g
    change d.place T (B.C k)=H
    rwa [g]
  right
  refine ⟨.inr z,by simp,?_⟩
  rw [S.labels index extent,e,d.place_zero,zero_add]
  exact u

theorem fresh_cost (d : Cut q) (touch : Bool → K) (index : R → ZMod T)
    (hv : ∀ r h, B.v r h≠0) (hw : ∀ r k, B.w r k≠0)
    (r : R) (i : Row R E) (k : Expanded K Bool T) :
    (extendFrame d B touch index extent).value r i k≠0 := by
  apply mul_ne_zero
  · exact d.extend_ne_zero extent (B.v r) (hv r) _
  rcases k with k|⟨f,z⟩
  · exact hw r k
  exact mul_ne_zero (hw r (touch f)) (ph_ne (index r) z)

#print axioms Seed.covers
#print axioms fresh_cost
end
end RectangularH3.Wide29.Forest39
