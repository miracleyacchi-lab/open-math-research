import PaperFibreSpecialize88

/-! Finite nonvanishing conditions on actual base records preserve joint
polynomial density once none of the prescribed conditions is the zero
polynomial on the record-coordinate space. -/
namespace RectangularH3.Paper
open MvPolynomial
open scoped BigOperators
variable {K I G : Type} [Field K] [Fintype G]

theorem dense_open91 (S : Set (I → K)) (hS : PolynomialDense88 S)
    (g : G → MvPolynomial I K) (hg : ∀ j,g j ≠ 0) :
    PolynomialDense88 {x | x ∈ S ∧ ∀ j, eval x (g j) ≠ 0} := by
  classical
  intro p hp
  have hd : (∏ j,g j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hg j)
  obtain ⟨x,hx,hp'⟩ := hS (p*(∏ j,g j)) (mul_ne_zero hp hd)
  rw [map_mul,mul_ne_zero_iff,map_prod] at hp'
  exact ⟨x,⟨hx,fun j => (Finset.prod_ne_zero_iff.mp hp'.2) _ (Finset.mem_univ j)⟩,hp'.1⟩

#print axioms dense_open91
end RectangularH3.Paper
