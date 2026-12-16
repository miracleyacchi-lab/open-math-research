import EchoForestRows39
import EchoForestReduced39

/-! A finite, explicitly addressed matrix suffices at the entrance.
Each row is a designated one of the actual small-system rows. -/
namespace RectangularH3.Wide29.Forest39
noncomputable section
open scoped Classical
variable {R E K W : Type} {q : ℕ}
    (B : Frame R E K q) (σ : W → E × K) (r₀ : R) (c : K)

inductive Probe (B : Frame R E K q) (σ : W → E × K) (r₀ : R) (c : K) : (W → ℂ) → Prop where
  | axis (r : R) (t : Bool) (h : (r,t)≠(r₀,false)) : Probe B σ r₀ c (num B σ r t c)
  | rim (k : K) (h : k≠c) : Probe B σ r₀ c (num B σ r₀ false k)
  | extra (e : E) : Probe B σ r₀ c (extraAt σ e c)

variable [Fintype K] [Fintype W]
inductive EqRow (B : Frame R E K q) (σ : W → E × K) (r₀ : R) (c : K) : (W → ℂ) → Prop where
  | sums (r : R) (e : E) : EqRow B σ r₀ c (across B σ r e)
  | hole (r : R) (h : ZMod q) (n : ∀ k, B.C k≠h) : EqRow B σ r₀ c (window B σ r h)
  | mixed (r m : R) (t : Bool) (n : m≠r) : EqRow B σ r₀ c (cross B σ r m t)
  | corner : EqRow B σ r₀ c (num B σ r₀ false c)

def Full : Prop :=
  ∀ x, (∀ y, EqRow B σ r₀ c y → dot y x=0) →
    ∀ y, Probe B σ r₀ c y → dot y x=0 → ∀ u, x u=0

variable [Fintype E] [NeZero q] {B σ r₀ c} {g : E → K → ℂ}
    (hi : Function.Injective σ) (hn : ∀ r i k, B.value r i k≠0)
include hi hn

theorem necessary (P : Reduced B.p B.U B.C B.x B.v B.w (arm σ) r₀ c g) :
    ∀ y, EqRow B σ r₀ c y → dot y (pick σ g)=0 := by
  intro y h
  cases h with
  | sums r e => exact (across_eq B hi P.blocked r e).symm.trans (P.extra r e)
  | hole r h n => exact (window_eq B hi P.blocked r h).symm.trans (P.gap r h n)
  | mixed r m t n => exact (cross_eq B hi P.blocked r m t).symm.trans (P.cross r m n t)
  | corner =>
    have h : B.signal g (.inl (r₀,false)) c=0 := P.corner
    rw [signal_eq B hi P.blocked] at h
    exact (div_eq_zero_iff.mp h).resolve_right (hn _ _ _)

theorem solved (h : Full B σ r₀ c) :
    Resolves B.p B.U B.C B.x B.v B.w (arm σ) r₀ c := by
  intro f P
  by_cases z : ∀ u, pick σ f u=0
  · exact .inl (pick_zero P.blocked z)
  have obs (y : W → ℂ) (p : Probe B σ r₀ c y) : dot y (pick σ f)≠0 :=
    fun n => z (h _ (necessary hi hn P) y p n)
  right
  constructor
  · intro i e
    rcases i with ⟨r,t⟩|e'
    · change B.signal f (.inl (r,t)) c≠0
      rw [signal_eq B hi P.blocked]
      exact div_ne_zero (obs _ (.axis r t (fun g => e (congrArg Sum.inl g)))) (hn _ _ _)
    change f e' c≠0
    rw [extraAt_eq hi P.blocked]
    exact obs _ (.extra e')
  intro k e
  change B.signal f (.inl (r₀,false)) k≠0
  rw [signal_eq B hi P.blocked]
  exact div_ne_zero (obs _ (.rim k e)) (hn _ _ _)

#print axioms necessary
#print axioms solved
end
end RectangularH3.Wide29.Forest39
