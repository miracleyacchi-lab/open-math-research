import SmallWideCommonLocal91
import Mathlib.Data.Fintype.Prod

namespace RectangularH3.SmallWide
open Matrix
open scoped Matrix BigOperators
variable {K J D S H : Type*} [Field K] [Fintype J] [Fintype D] [Fintype S]
  [DecidableEq J]

noncomputable def shortPoolRows91 (slot : S ↪ H)
    (M : S → Matrix (Option D) (Option D) K) :
    S × Option D → (Option D × H → K) := by
  classical
  exact fun si kh => if slot si.1=kh.2 then M si.1 si.2 kh.1 else 0

/-- Coordinate-disjoint third witnesses do not count any fictitious tests:
each selected physical label uses its own existing middle rows. -/
theorem short_pool_independent91 (slot : S ↪ H)
    (M : S → Matrix (Option D) (Option D) K)
    (hM : ∀ s, LinearIndependent K (M s).row) :
    LinearIndependent K (shortPoolRows91 slot M) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h p
  have hf : ∑ k : Option D, f (p.1,k) • (M p.1).row k = 0 := by
    funext v
    have hv := congrFun h (v,slot p.1)
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply,shortPoolRows91] at hv ⊢
    rw [Finset.sum_eq_single p.1] at hv
    · simpa [Matrix.row] using hv
    · intro s _ hne
      have hs : slot s ≠ slot p.1 := fun he => hne (slot.injective he)
      simp [hs]
    · simp
  exact Fintype.linearIndependent_iff.mp (hM p.1) (fun k => f (p.1,k)) hf p.2

variable [Infinite K] [DecidableEq D]

/-- Genuine simultaneous local witness for selected labels whose third
directions can be assigned disjoint coordinate slots. -/
theorem short_pool_actual91 (t : J → K) (ht : Function.Injective t)
    (w : D → J → K) (hw : LinearIndependent K w) (hz : ∀ k, ∑ j, w k j = 0)
    (lab : S ↪ J) (slot : S ↪ H) :
    ∃ Y : Matrix J (Option D) K, LinearIndependent K
      (shortPoolRows91 slot (fun s => Matrix.of (linearVelocityRows91 t w (lab s))*Y)) := by
  classical
  obtain ⟨Y,hY⟩ := common_linear_velocity91 t ht w hw hz
  refine ⟨Y, short_pool_independent91 slot _ (fun s => ?_)⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hY (lab s))))

#print axioms short_pool_actual91
end RectangularH3.SmallWide
