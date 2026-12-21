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
  have he : (fun i : RawCyclic2342 =>
      (aeval (R := ℂ) t)
        (Sum.elim (MvPolynomial.X : RawYZ2320 → MvPolynomial RawYZ2320 ℂ) (fun _ => 0) i)) =
        physicalSeed2342 t := by
    funext a
    rcases a with a|a <;> simp [physicalSeed2342]
  rw [he]

#print axioms eval_forget_aux0005
end RectangularH3.G29OneTarget
