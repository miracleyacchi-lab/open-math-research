import PolesHitConormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped Matrix BigOperators
variable {K : Type*} [Field K]

def polesAxis (j : Fin 3) : Fin 3 → K := fun i => if i=j then 1 else 0

/-- Same prescribed hit vectors with the actual parameters occurring
in POLES (3); none are taken from an independent target specialization. -/
theorem poles_choose_hit_denominator (b c a : K) (hb : b ≠ 0) (hc : c ≠ 0)
    (ha : a ≠ b) :
    ∃ d : K, d ≠ 0 ∧ b * (1 + c / d) = a := by
  let d := c*b/(a-b)
  have hd : d ≠ 0 := div_ne_zero (mul_ne_zero hc hb) (sub_ne_zero.mpr ha)
  refine ⟨d,hd,?_⟩
  dsimp [d]
  field_simp [hb,hc,sub_ne_zero.mpr ha]
  ring

/-- The two prescribed axes and the one target's own extra radial
span exactly when the original extra radial's third component is nonzero. -/
theorem poles_two_axis_guard (z : Fin 3 → K) (η : K)
    (hz : z 2 ≠ 0) (hη : η ≠ 0) :
    Submodule.span K ({z,η • polesAxis 0,η • polesAxis 1} : Set (Fin 3 → K))=⊤ := by
  classical
  let A : Matrix (Fin 3) (Fin 3) K := fun i j =>
    if j=0 then η • polesAxis 0 i else
      if j=1 then η • polesAxis 1 i else z i
  have hd : A.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simpa [A,polesAxis] using mul_ne_zero (mul_ne_zero hη hη) hz
  have hsur : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hr : Set.range A.col = ({z,η • polesAxis 0,η • polesAxis 1} : Set (Fin 3 → K)) := by
    ext x
    have c0 : A.col 0 = η • polesAxis 0 := by funext i; change A i 0 = _; simp [A]
    have c1 : A.col 1 = η • polesAxis 1 := by funext i; change A i 1 = _; simp [A]
    have c2 : A.col 2 = z := by funext i; change A i 2 = _; simp [A]
    constructor
    · intro hx
      obtain ⟨j,rfl⟩ := hx
      fin_cases j <;> simp [c0,c1,c2]
    · intro hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨2,c2⟩
      · exact ⟨0,c0⟩
      · exact ⟨1,c1⟩
  rw [←hr,← Matrix.range_mulVecLin]
  exact LinearMap.range_eq_top.mpr hsur

def polesDesiredAxis (n u v : ℕ) (t : Fin 3) : Fin 3 :=
  if v<n then (if t.val=0 then 1 else 0) else (if u=0 then 0 else 1)

theorem poles_different_hits_desired_axes {n m u u' v : ℕ} {t t' : Fin 3}
    (hu : u<n) (hu' : u'<n) (hv : v<m) (hm : m≤n+1)
    (hdiff : (u,t) ≠ (u',t'))
    (h₁ : polesHit n m u v t) (h₂ : polesHit n m u' v t') :
    (polesDesiredAxis n u v t=0 ∧ polesDesiredAxis n u' v t'=1) ∨
      (polesDesiredAxis n u v t=1 ∧ polesDesiredAxis n u' v t'=0) := by
  obtain h1|h1 := (poles_original_hit_iff hu hv hm).mp h₁ <;>
    obtain h2|h2 := (poles_original_hit_iff hu' hv hm).mp h₂
  · obtain ⟨hn,heu,ht⟩ := h1
    obtain ⟨_,heu',ht'⟩ := h2
    have hd : t.val ≠ t'.val := fun h => hdiff (Prod.ext (heu.trans heu'.symm) (Fin.ext h))
    by_cases ht0 : t.val=0
    · have ht1 : t'.val≠0 := by omega
      simp [polesDesiredAxis,hn,ht0,ht1]
    · have ht1 : t'.val=0 := by omega
      simp [polesDesiredAxis,hn,ht0,ht1]
  · omega
  · omega
  · obtain ⟨he,hu0,ht⟩ := h1
    obtain ⟨_,hu1,ht'⟩ := h2
    have hn : ¬v<n := by omega
    have hu' : u≠u' := fun h => hdiff (Prod.ext h (Fin.ext (ht.trans ht'.symm)))
    by_cases h : u=0
    · have hh : u'≠0 := by omega
      simp [polesDesiredAxis,hn,h,hh]
    · have hh : u'=0 := by omega
      simp [polesDesiredAxis,hn,h,hh]

/-- Guard hhitGuard for the original ordered hit roster, using one
target-extra radial z and one nonzero scale η at the same point. -/
theorem poles_literal_hit_span {n m u u' v : ℕ} {t t' : Fin 3}
    (hu : u<n) (hu' : u'<n) (hv : v<m) (hm : m≤n+1)
    (hdiff : (u,t) ≠ (u',t'))
    (h₁ : polesHit n m u v t) (h₂ : polesHit n m u' v t')
    (z : Fin 3 → K) (η : K) (hz : z 2≠0) (hη : η≠0) :
    Submodule.span K ({z,η • polesAxis (polesDesiredAxis n u v t),
      η • polesAxis (polesDesiredAxis n u' v t')} : Set (Fin 3 → K))=⊤ := by
  rcases poles_different_hits_desired_axes hu hu' hv hm hdiff h₁ h₂ with
    ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
    exact poles_two_axis_guard z η hz hη
  · rw [h,h']
    have he : ({z,η • polesAxis 1,η • polesAxis 0} : Set (Fin 3 → K)) =
        {z,η • polesAxis 0,η • polesAxis 1} := by
      ext w; simp [or_comm]
    rw [he]
    exact poles_two_axis_guard z η hz hη

#print axioms poles_choose_hit_denominator
#print axioms poles_literal_hit_span
end RectangularH3.FiveCorePoles
