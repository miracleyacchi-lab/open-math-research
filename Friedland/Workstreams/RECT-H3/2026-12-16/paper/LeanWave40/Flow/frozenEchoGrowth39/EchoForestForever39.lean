import EchoForestCover39
import EchoForestGrowth39

/-! One fixed finite seed gives every larger denominator of its
parity after an explicit start. There is no test at the new width. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section

def Progression (s j q : ℕ) : Prop :=
  ∀ T, j≤T → Scaled (s+2) (q+2*T) (j*(q+2*T)+1) 1 (q+2*T-s)

variable {s j q : ℕ}

theorem Seed.series {R E K Y : Type} [Fintype R] [Fintype E] [Fintype K] [Fintype Y]
    [NeZero q] {d : Cut q} {B : Frame R E K q} {holes : Y → E × K} {c : K}
    {touch : Bool → K} {r₀ : R}
    (S : Seed d B holes c touch)
    (hc : Function.Injective B.C) (hp : B.p r₀=0) (hz : B.C c=0)
    (hv : ∀ m h, B.v m h≠0) (hw : ∀ m k, B.w m k≠0)
    (hs : Fintype.card (Row R E)=s+2)
    (hk : Fintype.card K+s=q) (hr : Fintype.card R=j)
    (hy : 2*(j*q+1)+Fintype.card Y=(s+2)*Fintype.card K)
    (cover : Covers (label B.p B.U) B.C (low r₀) c)
    (test : Resolves B.p B.U B.C B.x B.v B.w holes r₀ c) :
    Progression s j q := by
  intro T ht
  have hj := Fintype.card_pos_iff.mpr (show Nonempty R from ⟨r₀⟩)
  let _ : NeZero T := ⟨by omega⟩
  let _ : NeZero (q+2*T) := ⟨by omega⟩
  let _ : Cyclic T := Echo37.root T
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card R≤Fintype.card (ZMod T) by rw [hr,ZMod.card];exact ht)
  have I := S.bend (Q:=q+2*T) rfl i.injective
  exact I.paid test hs hk hr hy (by rw [Fintype.card_bool])
    (d.join_inj (T:=T) (Q:=q+2*T) rfl hc)
    (fresh_cost (Q:=q+2*T) rfl d touch i hv hw)
    (S.covers (Q:=q+2*T) rfl i hp hz cover)

theorem every (A : Progression s j q) (B : Progression s j (q+1))
    (m : ℕ) (h : q+2*j≤m) :
    Scaled (s+2) m (j*m+1) 1 (m-s) := by
  let T := (m-q)/2
  have n : j≤T := by unfold T;omega
  by_cases e : m=q+2*T
  · rw [e];exact A T n
  have w : m=q+1+2*T := by unfold T at *;omega
  rw [w]
  exact B T n

#print axioms Seed.series
#print axioms every
end
end RectangularH3.Wide29.Forest39
