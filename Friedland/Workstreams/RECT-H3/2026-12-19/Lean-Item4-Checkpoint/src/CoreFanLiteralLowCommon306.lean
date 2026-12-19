import CoreFanLiteralContactSum302
import CoreFanLiteralLowPreimage301

/-! For one polynomial conormal word, the low-branch second-factor
readouts at all actual marks are obtained on one common open. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section

theorem fan_literal_all_low_preimages306 {a b c r : ℕ}
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ) :
    ∃ d : Fin r → ℕ,
      ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial (Arm293 a b c r) ℂ),
        Generic (fun x => ∀ i,
          ker ((Q i).map (eval x)).mulVecLin =
            ((actualContactSum302 f x).comap
              ((pairPoly300 i).map (eval x)).mulVecLin).map
                ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval x)).mulVecLin) := by
  classical
  obtain ⟨_,A,hA⟩ := contact_sum_polynomial302 f
  choose d Q hQ using fun i => literal_low_preimage301 A i
  refine ⟨d,Q, (hA.and (generic_forall hQ)).mono ?_⟩
  rintro x ⟨h₁,h₂⟩ i
  simpa only [h₁] using h₂ i

#print axioms fan_literal_all_low_preimages306
end
end RectangularH3.FortyEight.SmallWide
