import SecondCore88
import Mathlib.Algebra.Module.LinearMap.Basic

/-! Exact kernel coordinates for WIDTHFREE_SECOND when all extra rows use
the same P. The formula preserves the original physical row variables. -/
namespace RectangularH3.SecondCore87
open scoped BigOperators
variable {K Y D J : Type*} [Field K] [Fintype J]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]

def manyCore88 (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (C : J → Y →ₗ[K] Y)
    (u v : Y) (x : J → Y) : Y × D :=
  (u + A v + ∑ j, C j (x j), P v + ∑ j, P (x j))

theorem many_core_kernel88 (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D)
    (C : J → Y →ₗ[K] Y) (agree : ∀ v : Y, P v = 0 → A v = v)
    (u v : Y) (x : J → Y) :
    manyCore88 A P C u v x = 0 ↔
    ∃ w : LinearMap.ker P, v = (w : Y) - ∑ j, x j ∧
      u = -(w : Y) - ∑ j, (C j (x j) - A (x j)) := by
  have hA : A (∑ j, x j) = ∑ j, A (x j) := map_sum A _ _
  have hP : P (∑ j, x j) = ∑ j, P (x j) := map_sum P _ _
  have hdiff : (∑ j, (C j (x j) - A (x j))) = (∑ j, C j (x j)) - ∑ j, A (x j) :=
    by rw [Finset.sum_sub_distrib]
  constructor
  · intro h
    have hp : P v + ∑ j, P (x j) = 0 := congrArg Prod.snd h
    have hu : u + A v + ∑ j, C j (x j) = 0 := congrArg Prod.fst h
    have hz : P (v + ∑ j, x j) = 0 := by rw [map_add,hP,hp]
    refine ⟨⟨v + ∑ j, x j,hz⟩,by simp,?_⟩
    have ha := agree _ hz
    rw [map_add,hA] at ha
    change u = -(v + ∑ j, x j) - _
    rw [← ha, hdiff]
    calc
      u = -(A v + ∑ j, C j (x j)) :=
        eq_neg_of_add_eq_zero_left (by simpa only [← add_assoc] using hu)
      _ = _ := by abel
  · rintro ⟨w,hv,hu⟩
    have hw : P (w : Y) = 0 := w.property
    rw [manyCore88,hv,hu,map_sub,map_sub,agree _ hw,hw,hA,hP,hdiff]
    apply Prod.ext
    · change _ = (0 : Y)
      abel
    · change _ = (0 : D)
      abel

#print axioms many_core_kernel88
end RectangularH3.SecondCore87
