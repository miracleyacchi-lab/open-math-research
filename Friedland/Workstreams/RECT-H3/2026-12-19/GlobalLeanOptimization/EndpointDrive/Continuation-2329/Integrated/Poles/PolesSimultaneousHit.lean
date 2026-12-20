import PolesOnOffGuardExplicit
import PolesSameDenominator

namespace RectangularH3.FiveCorePoles
variable {K : Type*} [Field K] [CharZero K]

def polesDesiredSlope (n u v : ℕ) (t : Fin 3) (i : Fin 2) : K :=
  if i.val=0 ∨ polesDesiredAxis n u v t = (polesPlaneAxes t).1 then 1/2 else -1/2

theorem poles_desired_slope_nonzero (n u v : ℕ) (t : Fin 3) (i : Fin 2) :
    (polesDesiredSlope n u v t i : K) ≠ 0 := by
  unfold polesDesiredSlope
  split <;> norm_num

theorem poles_desired_axis_in_plane {n m u v : ℕ} {t : Fin 3}
    (hu : u<n) (hv : v<m) (hm : m≤n+1) (hit : polesHit n m u v t) :
    polesDesiredAxis n u v t = (polesPlaneAxes t).1 ∨
    polesDesiredAxis n u v t = (polesPlaneAxes t).2 := by
  rcases (poles_original_hit_iff hu hv hm).mp hit with ⟨hn,_,ht⟩|⟨rfl,_,ht⟩
  · by_cases ht0 : t.val=0
    · simp [polesDesiredAxis,polesPlaneAxes,hn,ht0]
    · have ht1 : t.val=1 := by omega
      simp [polesDesiredAxis,polesPlaneAxes,hn,ht1]
  · by_cases hu0 : u=0 <;> simp [polesDesiredAxis,polesPlaneAxes,ht,hu0]

theorem poles_plane_axes_distinct (t : Fin 3) :
    (polesPlaneAxes t).1 ≠ (polesPlaneAxes t).2 := by
  fin_cases t <;> decide

theorem poles_desired_vector {n m u v : ℕ} {t : Fin 3}
    (hu : u<n) (hv : v<m) (hm : m≤n+1) (hit : polesHit n m u v t) (η : K) :
    (η * polesDesiredSlope (K := K) n u v t 0) • polesPlaneFrame t 0 +
      (η * polesDesiredSlope n u v t 1) • polesPlaneFrame t 1 =
      η • polesAxis (K := K) (polesDesiredAxis n u v t) := by
  have hn := poles_plane_axes_distinct t
  obtain h|h := poles_desired_axis_in_plane hu hv hm hit
  · funext j
    simp [polesDesiredSlope,polesPlaneFrame,h]
    ring
  · funext j
    simp [polesDesiredSlope,polesPlaneFrame,h,Ne.symm hn]
    ring

theorem poles_physical_coeff_nonzero {n m u v : ℕ} {t : Fin 3}
    (hu : u<n) (hv : v<m) (hm : m≤n+1) (hit : polesHit n m u v t) (i : Fin 2) :
    (polesPhysicalCoefficient n m u v t i : K) ≠ 0 := by
  have h := poles_hit_paired_coefficients hu hv hm hit
  fin_cases t <;> fin_cases i <;>
    simp [polesPhysicalCoefficient,polesPlaneAxes,polesPhysicalH] <;>
    exact_mod_cast (by
      first | exact h.1 | exact h.2 : _)

/-- All actual hit guards use one b-array, one d-array, one scale,
and a common radial per target. Off-hit and on-hit with that same
radial are obtained without putting conditions on d at other targets. -/
theorem poles_simultaneous_literal_hit_guards [Infinite K] {n m : ℕ}
    (hm : m≤n+1) (b : Fin n → Fin 3 → Fin 2 → K)
    (hb : ∀ u t i, b u t i ≠ 0)
    (z : Fin m → Fin 3 → K) (hz : ∀ v j, z v j ≠ 0) :
    ∃ d : Fin n → Fin 3 → Fin 2 → K,
      (∀ u t i, d u t i ≠ 0) ∧
      (∀ u u' : Fin n, ∀ v : Fin m, ∀ t t', (u,t) ≠ (u',t') →
        polesHit n m u.val v.val t → polesHit n m u'.val v.val t' →
        Submodule.span K ({z v,
          polesActualHitVector (b u t) (polesPhysicalCoefficient n m u.val v.val t)
            (d u t) (polesPlaneFrame t),
          polesActualHitVector (b u' t') (polesPhysicalCoefficient n m u'.val v.val t')
            (d u' t') (polesPlaneFrame t')} : Set (Fin 3 → K))=⊤) ∧
      (∀ u : Fin n, ∀ v : Fin m, ∀ t, ¬polesHit n m u.val v.val t →
        Submodule.span K ({polesPlaneFrame t 0,polesPlaneFrame t 1,
          polesPhysicalH n m u.val v.val} : Set (Fin 3 → K)) = ⊤) ∧
      (∀ v t, Submodule.span K ({polesPlaneFrame t 0,polesPlaneFrame t 1,z v} :
        Set (Fin 3 → K)) = ⊤) := by
  let s (p : Fin n × Fin m × Fin 3 × Fin 2) : K :=
    polesDesiredSlope n p.1.val p.2.1.val p.2.2.1 p.2.2.2
  let B (p : Fin n × Fin m × Fin 3 × Fin 2) : K := b p.1 p.2.2.1 p.2.2.2
  obtain ⟨η,hη,havoid⟩ := poles_choose_common_scale s B
    (fun p => poles_desired_slope_nonzero n p.1.val p.2.1.val p.2.2.1 p.2.2.2)
  let c (u : Fin n) (v : Fin m) (t : Fin 3) : Fin 2 → K :=
    polesPhysicalCoefficient n m u.val v.val t
  let a (u : Fin n) (v : Fin m) (t : Fin 3) (i : Fin 2) : K :=
    η * polesDesiredSlope n u.val v.val t i
  obtain ⟨d,hd,hread⟩ := poles_source_denominators hm b c a hb
    (fun u v _ i h => poles_physical_coeff_nonzero u.isLt v.isLt hm h i)
    (fun u v t i _ => havoid (u,v,t,i))
  have hvect (u : Fin n) (v : Fin m) (t : Fin 3)
      (hit : polesHit n m u.val v.val t) :
      polesActualHitVector (b u t) (c u v t) (d u t) (polesPlaneFrame t) =
        η • polesAxis (K := K) (polesDesiredAxis n u.val v.val t) := by
    unfold polesActualHitVector
    rw [hread u v t 0 hit,hread u v t 1 hit]
    exact poles_desired_vector u.isLt v.isLt hm hit η
  refine ⟨d,hd,?_,?_,?_⟩
  · intro u u' v t t' hneq h h'
    change Submodule.span K ({z v, polesActualHitVector (b u t) (c u v t) (d u t)
      (polesPlaneFrame t), polesActualHitVector (b u' t') (c u' v t') (d u' t')
      (polesPlaneFrame t')} : Set (Fin 3 → K))=⊤
    rw [hvect u v t h,hvect u' v t' h']
    exact poles_literal_hit_span u.isLt u'.isLt v.isLt hm
      (fun he : (u.val,t) = (u'.val,t') => hneq
        (Prod.ext (Fin.ext (congrArg (fun p : ℕ × Fin 3 => p.1) he))
          (congrArg (fun p : ℕ × Fin 3 => p.2) he)))
      h h' (z v) η (hz v 2) hη
  · intro u v t h
    exact poles_physical_off_guard h
  · intro v t
    exact poles_plane_guard t (z v) (hz v t)

#print axioms poles_simultaneous_literal_hit_guards
end RectangularH3.FiveCorePoles
