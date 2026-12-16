import PencilCauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The universal constant correction from the one middle-factor
relation is absorbed by rescaling the rows and columns of a Cauchy test. -/
namespace RectangularH3.OneSided

open scoped BigOperators

theorem centered_cauchy_kernel {I J : Type*} [Fintype I] [Fintype J]
    (u : I → ℂ) (v : J → ℂ) (s : ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (hus : ∀ i, s ≠ u i) (hvs : ∀ j, s ≠ v j)
    (hc : Fintype.card I ≤ Fintype.card J)
    (w : I → ℂ)
    (hz : ∀ j, ∑ i, w i * ((u i-v j)⁻¹ - (s-v j)⁻¹) = 0) :
    ∀ i, w i = 0 := by
  classical
  have ht (j : J) :
      ∑ i, (w i * (s-u i)) / ((-v j) + u i) = 0 := by
    have H := congrArg (fun z : ℂ => z * (s-v j)) (hz j)
    simp only [Finset.sum_mul,zero_mul] at H
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans H
    rw [add_comm, ← sub_eq_add_neg]
    field_simp [sub_ne_zero.mpr (hd i j),sub_ne_zero.mpr (hvs j)]
    ring
  have hh := Packing.cauchy_kernel u (fun j => -v j) hu
    (fun _ _ h => hv (neg_injective h))
    (fun i j => by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr (hd i j))
    hc (fun i => w i*(s-u i)) ht
  intro i
  exact (mul_eq_zero.mp (hh i)).resolve_right (sub_ne_zero.mpr (hus i))

theorem pair_kernel {x y p q : ℂ} (hp : p ≠ q)
    (h₀ : x+y=0) (h₁ : p*x+q*y=0) : x=0 ∧ y=0 := by
  have hz : (p-q)*x=0 := calc
    _ = (p*x+q*y)-q*(x+y) := by ring
    _ = 0 := by rw [h₀,h₁,mul_zero,sub_zero]
  have hx := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp)
  exact ⟨hx,by simpa [hx] using h₀⟩

#print axioms centered_cauchy_kernel
#print axioms pair_kernel
end RectangularH3.OneSided
