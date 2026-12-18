import SplitProjectedGate160
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.SmallWide.Split160
open Matrix MvPolynomial
noncomputable section

variable {I V : Type*}
def gateProduct [Fintype I] (G : I → MvPolynomial V ℂ) := ∏ i,G i

theorem gateProduct_ne_zero [Fintype I] (G : I → MvPolynomial V ℂ)
    (h : ∀ i,G i≠0) : gateProduct G ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

theorem eval_gateProduct_ne [Fintype I] (G : I → MvPolynomial V ℂ)
    (p : V → ℂ) (h : eval p (gateProduct G) ≠ 0) (i : I) : eval p (G i) ≠ 0 := by
  rw [gateProduct,map_prod] at h
  exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)

/-- Middle and third variables may live in one common parameter space.
Nonzero chart gates stay nonzero upon embedding either variable block. -/
theorem rename_gate_ne {W : Type*} (f : V ↪ W) (P : MvPolynomial V ℂ)
    (h : P≠0) : rename f P ≠ 0 := by
  exact fun he => h ((rename_injective (⇑f) f.injective) (by rw [he,map_zero]))

#print axioms gateProduct_ne_zero
#print axioms eval_gateProduct_ne
#print axioms rename_gate_ne
end
end RectangularH3.SmallWide.Split160
