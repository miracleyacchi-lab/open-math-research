import PacketOverflowExterior

/-! Rank on a common raw coordinate space after clearing rational
denominators row by row. Each individual seed may be different. -/
namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V I J : Type*} [Fintype J]

def rowClear (d : I → ℂ) (A : Matrix I J ℂ) : Matrix I J ℂ :=
  fun i j => d i * A i j

theorem rowClear_apply (d : I → ℂ) (A : Matrix I J ℂ) (w : J → ℂ) (i : I) :
    (rowClear d A).mulVec w i = d i * A.mulVec w i := by
  simp only [Matrix.mulVec_apply_eq_sum, rowClear, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem rowClear_onto_iff (d : I → ℂ) (A : Matrix I J ℂ) (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (rowClear d A).mulVec ↔ Function.Surjective A.mulVec := by
  constructor
  · intro h v
    obtain ⟨w,hw⟩ := h (fun i => d i * v i)
    refine ⟨w,?_⟩
    funext i
    have hi := congrFun hw i
    rw [rowClear_apply] at hi
    exact mul_left_cancel₀ (hd i) hi
  · intro h v
    obtain ⟨w,hw⟩ := h (fun i => (d i)⁻¹ * v i)
    refine ⟨w,?_⟩
    funext i
    rw [rowClear_apply,hw]
    simp [hd i]

theorem nonzero_chart (D : MvPolynomial V ℂ) (x : V → ℂ) (h : eval x D ≠ 0) :
    Chart (fun v => eval v D ≠ 0) :=
  ⟨D,by intro hz; rw [hz,map_zero] at h; exact h rfl,fun _ h => h⟩

/-- A useful condition G, e.g. pivot determinants, is retained on an
entire common chart. A polynomial row-scaled matrix is tested at its own
seed using the genuine rational chart, not a surrogate rank. -/
theorem moving_rank [Fintype I] (D : MvPolynomial V ℂ) (δ : I → MvPolynomial V ℂ)
    (M : Matrix I J (MvPolynomial V ℂ)) (A : (V → ℂ) → Matrix I J ℂ)
    (hclear : ∀ v, eval v D ≠ 0 →
      M.map (eval v) = rowClear (fun i => eval v (δ i)) (A v))
    (seed : V → ℂ) (hD : eval seed D ≠ 0) (hδ : ∀ i, eval seed (δ i) ≠ 0)
    (hA : Function.Surjective (A seed).mulVec) :
    Chart (fun v => eval v D ≠ 0 ∧ (∀ i, eval v (δ i) ≠ 0) ∧
      Function.Surjective (A v).mulVec) := by
  have hM : Function.Surjective (M.map (eval seed)).mulVec := by
    rw [hclear _ hD]
    exact (rowClear_onto_iff _ _ hδ).2 hA
  apply ((nonzero_chart D seed hD).pair
    ((Chart.all fun i => nonzero_chart (δ i) seed (hδ i)).pair
      (chart_surjective M seed hM))).mono
  rintro v ⟨hD',hδ',hM'⟩
  rw [hclear _ hD'] at hM'
  exact ⟨hD',hδ',(rowClear_onto_iff _ _ hδ').1 hM'⟩

/-- Tests may share all original raw coordinates, and their seeds and the
dimensions of their localized matrices need not agree. -/
theorem simultaneous_moving {ι : Type*} [Fintype ι] {G : ι → (V → ℂ) → Prop}
    (h : ∀ i, Chart (G i)) : Chart (fun p => ∀ i, G i p) := Chart.all h

#print axioms moving_rank
end
end RectangularH3.Packet.Overflow
