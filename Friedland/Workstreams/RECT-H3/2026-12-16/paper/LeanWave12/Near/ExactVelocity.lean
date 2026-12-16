import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An exact triangular two-plane tangent reduction. The motion occurs
in just one plane, so the extracted transverse rows are genuine at a
nonzero specialization, not just formal derivatives at a limit. -/
namespace RectangularH3.OneSided
open scoped BigOperators

variable {K A B C I : Type*} [Field K] [Fintype I]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

abbrev Probes (K A B C : Type*) [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] := A →ₗ[K] B →ₗ[K] C →ₗ[K] K

variable (F : Probes K A B C)

structure Annihilates (x : I → A) (y : I → B) (z : I → C) : Prop where
  armA : ∀ i t, F t (y i) (z i) = 0
  armB : ∀ i t, F (x i) t (z i) = 0
  armC : ∀ i t, F (x i) (y i) t = 0

omit [Fintype I] in
private theorem tangent_diff {x : I → A} {y : I → B} {z : I → C}
    (h : Annihilates F x y z) (i j : I) :
    F (x j - x i) (y j) (z i) = 0 := by
  simp only [map_sub,LinearMap.sub_apply,h.armC j (z i),h.armB i (y j),sub_self]

omit [Fintype I] in
private theorem velocity_diff (u v : A) (s : I → K) (q : I → A) (i j : I) :
    (u + s j • v + q j) - (u + s i • v + q i) =
      (s j - s i) • v + (q j - q i) := by
  rw [sub_smul]
  abel

theorem honest_velocity {u v : A} {s : I → K} (hs : Function.Injective s)
    {q : I → A} {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u + s i • v + q i) y z)
    (w : I → K) (hw : ∑ j, w j • y j = 0) (i : I) :
    ∑ j, (w j / (s j - s i)) * F (q j - q i) (y j) (z i) = 0 := by
  classical
  have hi (j : I) : w j * F v (y j) (z i) +
      (w j / (s j - s i)) * F (q j - q i) (y j) (z i) = 0 := by
    by_cases hij : j=i
    · subst j
      simp [h.armA i v]
    · have hh := tangent_diff F h i j
      rw [velocity_diff] at hh
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hh
      have hn : s j - s i ≠ 0 := sub_ne_zero.mpr (fun he => hij (hs he))
      have H := congrArg (fun t : K => ((w j)/(s j-s i))*t) hh
      simp only [mul_add,mul_zero] at H
      rw [← mul_assoc,div_mul_cancel₀ _ hn] at H
      exact H
  have hbase : ∑ j, w j * F v (y j) (z i) = 0 := by
    have hq := congrArg (fun t : B => F v t (z i)) hw
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_zero,
      LinearMap.zero_apply] using hq
  have hsum : ∑ j, (w j * F v (y j) (z i) +
      (w j / (s j - s i)) * F (q j - q i) (y j) (z i)) = 0 := Finset.sum_eq_zero (fun j _ => hi j)
  rwa [Finset.sum_add_distrib,hbase,zero_add] at hsum

omit [Fintype I] in
theorem plane_pivot {u v : A} {s : I → K} (hs : Function.Injective s)
    {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u+s i • v) y z) (i j : I) :
    F v (y j) (z i) = 0 ∧ F u (y j) (z i) = 0 := by
  have hv : F v (y j) (z i) = 0 := by
    by_cases hij : j=i
    · subst j
      exact h.armA i v
    · have hh := tangent_diff F h i j
      have he : (u+s j • v)-(u+s i • v) = (s j-s i) • v := by rw [sub_smul]; abel
      rw [he] at hh
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (fun he' => hij (hs he')))
  refine ⟨hv,?_⟩
  have hu := h.armB i (y j)
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hv,mul_zero,add_zero] using hu

#print axioms honest_velocity
#print axioms plane_pivot
end RectangularH3.OneSided
