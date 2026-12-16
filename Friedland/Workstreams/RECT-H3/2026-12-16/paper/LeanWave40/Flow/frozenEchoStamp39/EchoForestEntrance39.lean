import EchoForestSystem39
import EchoForestForever39

/-! Finite entry certificate → actual chart for each width of one
parity. The number of inactive coordinates is derived, not supplied. -/
namespace RectangularH3.Wide29.Forest39
noncomputable section
open scoped Classical
variable {R E K W : Type} {q p j s : ℕ} [NeZero q] [Fact p.Prime]
    [Fintype R] [Fintype E] [Fintype K] [Fintype W] [DecidableEq W]
    {B : Frame R E K q} {σ : W → E × K} {r₀ : R} {c : K}
    {d : Cut q} {touch : Bool → K}
    {A : Matrix W W ℤ} {V : Matrix W W (ZMod p)} {k : W}

theorem Stamp.series (C : Stamp B σ r₀ c A V k)
    (S : Seed d B (arm σ) c touch) (hi : Function.Injective σ)
    (hc : Function.Injective B.C) (hp : B.p r₀=0) (hz : B.C c=0)
    (hv : ∀ m h, B.v m h≠0) (hw : ∀ m u, B.w m u≠0)
    (hs : 2*j+Fintype.card E=s+2)
    (hk : Fintype.card K+s=q) (hr : Fintype.card R=j)
    (hy : Fintype.card W=2*j*s+2)
    (cover : Covers (label B.p B.U) B.C (low r₀) c) :
    Progression s j q := by
  have hn (r : R) (i : Row R E) (k : K) : B.value r i k≠0 :=
    mul_ne_zero (hv _ _) (hw _ _)
  refine S.series hc hp hz hv hw ?_ hk hr ?_ cover (solved hi hn C.full)
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,hr]
    omega
  calc
    _ = 2*j*Fintype.card K+(Fintype.card W+Fintype.card (Vacant σ)) := by
      rw [←hk,hy];ring
    _ = (2*j+Fintype.card E)*Fintype.card K := by rw [bank_count hi,Nat.add_mul]
    _ = _ := by rw [hs]

#print axioms Stamp.series
end
end RectangularH3.Wide29.Forest39
