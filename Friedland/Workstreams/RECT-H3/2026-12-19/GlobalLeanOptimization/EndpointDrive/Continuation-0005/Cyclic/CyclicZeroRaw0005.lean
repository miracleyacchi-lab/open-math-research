import CyclicCommonMatrix2342
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.G29OneTarget
open MvPolynomial

noncomputable def forgetAux0005 : MvPolynomial RawCyclic2342 ℂ →ₐ[ℂ] MvPolynomial RawYZ2320 ℂ :=
  MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun _ => 0))

theorem eval_forget_aux0005 (t : RawYZ2320 → ℂ) (p : MvPolynomial RawCyclic2342 ℂ) :
    eval t (forgetAux0005 p) = eval (physicalSeed2342 t) p := by
  unfold forgetAux0005
  change aeval t (bind₁ (Sum.elim MvPolynomial.X (fun _ => 0)) p) = aeval (physicalSeed2342 t) p
  rw [aeval_bind₁]
  congr 1
  funext a
  rcases a with a|a <;> simp [physicalSeed2342]

#print axioms eval_forget_aux0005
end RectangularH3.G29OneTarget
