import ExplicitRankTwo
import CompactConeOpen
import ContactDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases

/-!
# Explicit rank-two probes coexist with common polynomial rank tests

The compact test set consists of normalized matrices whose selected
3×3 minors vanish. Thus no compactness of rank-one factorizations is
assumed. This result gives a joint witness, not a claim that the whole
rank-two-avoidance set has been formalized as a Zariski open.
-/

namespace RectangularH3.Contact
open scoped BigOperators

abbrev MinorVector (a b : ℕ) := Fin a × Fin b → ℂ
abbrev ProbeParams (a b : ℕ) (R : Type*) := R × (Fin a ⊕ Fin b) → ℂ

def minorCone (a b : ℕ) : Set (MinorVector a b) :=
  {M | ∀ p q r, (selectedMinor M p q r).det = 0}

theorem minorCone_closed (a b : ℕ) : IsClosed (minorCone a b) := by
  have he : minorCone a b = ⋂ p, ⋂ q, ⋂ r, {M | (selectedMinor M p q r).det = 0} := by
    ext M; simp [minorCone]
  rw [he]
  refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun r => ?_
  apply isClosed_eq _ continuous_const
  simp [Matrix.det_fin_three,selectedMinor]
  fun_prop

theorem scale_minorCone {a b : ℕ} (z : ℂ) (M : MinorVector a b)
    (hM : M ∈ minorCone a b) : z • M ∈ minorCone a b := by
  intro p q r
  have he : selectedMinor (z • M) p q r = z • selectedMinor M p q r := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, Matrix.det_smul, hM p q r, mul_zero]

def productTest {a b : ℕ} {R : Type*} (x : ProbeParams a b R) :
    MinorVector a b →ₗ[ℂ] (R → ℂ) where
  toFun M r := ∑ p, x (r,.inl p.1) * x (r,.inr p.2) * M p
  map_add' M N := by
    funext r
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c M := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)

theorem productTest_continuous {a b : ℕ} {R : Type*} :
    Continuous (fun xm : ProbeParams a b R × MinorVector a b => productTest xm.1 xm.2) := by
  apply continuous_pi
  intro r
  change Continuous (fun xm : ProbeParams a b R × MinorVector a b =>
    ∑ p : Fin a × Fin b, xm.1 (r,.inl p.1) * xm.1 (r,.inr p.2) * xm.2 p)
  refine continuous_finsetSum _ (fun p _ => ?_)
  let T := ProbeParams a b R × MinorVector a b
  have h₁ : Continuous (fun xm : T => xm.1 (r,.inl p.1)) :=
    (continuous_apply (r,Sum.inl p.1)).comp continuous_fst
  have h₂ : Continuous (fun xm : T => xm.1 (r,.inr p.2)) :=
    (continuous_apply (r,Sum.inr p.2)).comp continuous_fst
  have h₃ : Continuous (fun xm : T => xm.2 p) :=
    (continuous_apply p).comp continuous_snd
  exact (h₁.mul h₂).mul h₃

def DetectsMinorCone {a b : ℕ} {R : Type*} (z : ProbeParams a b R) : Prop :=
  ∀ M ∈ minorCone a b, productTest z M = 0 → M = 0

theorem detects_open {a b : ℕ} {R : Type*} :
    IsOpen {z : ProbeParams a b R | DetectsMinorCone z} := by
  exact open_kernel_avoids_cone _ (minorCone_closed _ _) scale_minorCone _ productTest_continuous

theorem moment_config_detects {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a+b) :
    ∃ z : ProbeParams a b (MomentLabel a b), DetectsMinorCone z := by
  let z : ProbeParams a b (MomentLabel a b) := fun (r,i) =>
    match i with
    | .inl i => momentX (2 : ℂ) r i
    | .inr j => momentY r j
  refine ⟨z, fun M hM ht => ?_⟩
  exact concrete_kills_minor_cone ha hb hsize M (fun r => congrFun ht r) hM

theorem joint_moment_detector {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a+b)
    {P : ProbeParams a b (MomentLabel a b) → Prop} (hP : Generic P) :
    ∃ z : ProbeParams a b (MomentLabel a b), P z ∧ DetectsMinorCone z := by
  obtain ⟨z,hz⟩ := moment_config_detects ha hb hsize
  obtain ⟨x,hx,hh⟩ := hP.meets_euclidean
    {x : ProbeParams a b (MomentLabel a b) | DetectsMinorCone x} detects_open ⟨z,hz⟩
  exact ⟨x,hh,hx⟩

#print axioms joint_moment_detector
end RectangularH3.Contact
