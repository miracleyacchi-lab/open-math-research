import PacketBinLimit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! Scale the true one-partial-donor divided differences at a collision of
slopes, keeping one private middle coordinate for each evaluation and band. -/
namespace RectangularH3.PaperOuter44.Receiver
open Matrix Filter Topology RectangularH3.Packet
noncomputable section
variable {I W : Type*} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]

abbrev CollisionIndex (I W : Type*) := I ⊕ (W × I)

/-- On the selected private columns, the ordinary rows are unit rows.
The band coefficient is the actual divided difference with v_i=0 and
v_j=1. Anchor columns are killed by this selected middle projection. -/
def collisionMinor (t : I → ℂ) (c : W → ℂ) (ε : ℂ) :
    Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ :=
  Matrix.of fun i j => match i,j with
  | .inl i,.inl j => if i=j then 1 else 0
  | .inr (w,i),.inr (z,j) => if w=z then (t j+c z*ε-t i)⁻¹ else 0
  | _,_ => 0

def collisionScale (c : W → ℂ) (ε : ℂ) (i : CollisionIndex I W) : ℂ :=
  Sum.elim (fun _ => 1) (fun q => c q.1*ε) i

def collisionScaled (t : I → ℂ) (c : W → ℂ) (ε : ℂ) :
    Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ :=
  Matrix.of fun i j => collisionScale c ε i * collisionMinor t c ε i j

omit [Fintype I] [Fintype W] in
theorem collisionScaled_tendsto (t : I → ℂ) (c : W → ℂ)
    (ht : Function.Injective t) (hc : ∀ w, c w ≠ 0)
    (i j : CollisionIndex I W) :
    Tendsto (fun ε => collisionScaled t c ε i j) (𝓝[≠] 0)
      (𝓝 ((1 : Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ) i j)) := by
  rcases i with i|⟨w,i⟩ <;> rcases j with j|⟨z,j⟩
  · simp only [collisionScaled,Matrix.of_apply,collisionScale,Sum.elim_inl,
      collisionMinor,one_mul,Matrix.one_apply,Sum.inl.injEq]
    exact tendsto_const_nhds
  · simp [collisionScaled,collisionScale,collisionMinor]
  · simp [collisionScaled,collisionScale,collisionMinor]
  · by_cases hw : w=z
    · subst z
      by_cases hi : i=j
      · subst j
        have h1 : ∀ᶠ ε in 𝓝[≠] (0:ℂ), collisionScaled t c ε (.inr (w,i)) (.inr (w,i))=1 := by
          filter_upwards [punctured_ne_zero] with ε hε
          simp only [collisionScaled,Matrix.of_apply,collisionScale,Sum.elim_inr,
            collisionMinor]
          have he : t i+c w*ε-t i=c w*ε := by ring
          rw [he]
          exact mul_inv_cancel₀ (mul_ne_zero (hc w) hε)
        simpa [Matrix.one_apply] using
          (tendsto_const_nhds (x := (1:ℂ))).congr' (h1.mono fun _ h => h.symm)
      · have hε : Tendsto (fun x : ℂ => x) (𝓝[≠] 0) (𝓝 0) := punctured_tendsto
        have hden : Tendsto (fun ε : ℂ => t j+c w*ε-t i) (𝓝[≠] 0) (𝓝 (t j-t i)) := by
          simpa only [mul_zero,add_zero] using
            (tendsto_const_nhds.add (tendsto_const_nhds.mul hε)).sub tendsto_const_nhds
        have hn : t j-t i≠0 := sub_ne_zero.mpr (ht.ne (Ne.symm hi))
        have hlim := ((tendsto_const_nhds (x := c w)).mul hε).mul (hden.inv₀ hn)
        simpa [collisionScaled,collisionScale,collisionMinor,Matrix.one_apply,hi]
          using hlim
    · simp [collisionScaled,collisionScale,collisionMinor,hw]

/-- Exact nonzero minor at a nonzero slope-collision parameter.
Injectivity of the raw (unscaled) minor follows without needing new columns. -/
theorem collision_minor_exists (t : I → ℂ) (c : W → ℂ)
    (ht : Function.Injective t) (hc : ∀ w, c w ≠ 0) :
    ∃ ε : ℂ, ε≠0 ∧ (collisionMinor t c ε).det≠0 := by
  let M := collisionScaled t c
  let one : Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ := 1
  have h1 : Function.Injective one.mulVec := by
    intro v w h
    simpa [one] using h
  have hs : ∀ᶠ ε in 𝓝[≠] (0:ℂ), Function.Injective (M ε).mulVec :=
    RectangularH3.Packet.Bin.limit_inj M one (collisionScaled_tendsto t c ht hc) h1
  obtain ⟨ε,hε,hinj⟩ := (punctured_ne_zero.and hs).exists
  refine ⟨ε,hε,?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply hinj
  funext i
  have h_i := congrFun h i
  change (collisionScaled t c ε).mulVec v i = (collisionScaled t c ε).mulVec w i
  simpa only [Matrix.mulVec_apply_eq_sum,collisionScaled,Matrix.of_apply,
    mul_assoc,←Finset.mul_sum] using congrArg (collisionScale c ε i * ·) h_i

#print axioms collision_minor_exists
end
end RectangularH3.PaperOuter44.Receiver
