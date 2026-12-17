import ActualFullOwnerStrict142
import ActualMixedGenuineSelect141
import ActualSingletonOpen133

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {a b c p k m n : ℕ}

/-- The full owners and genuine singleton labels produce true mixed
radical directions directly from the actual local Hessian kernel bound. -/
theorem actualMixedFromHessian142 (h : Strict a b c) (hlong : L a b < c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (hTc : ∀ z, IsConormal133 z (eval z ∘ T))
    (w : Word133 (expected a b c) a b c) (hw : WordEquivariant133 w)
    (hk : WordInKernel133 w) (hwitness : FirstWitness133 w)
    (ha : p+2 ≤ a) (hb : p+2*(k-1) < b) (hd : p+n ≤ b) (hsize : m ≤ p*n+k)
    (f : Fin p ↪ Fin (expected a b c)) (s : Fin k ↪ Fin (expected a b c))
    (hsep : ∀ i, s i ∉ Set.range f)
    (t : Fin (p+k) ↪ Fin (expected a b c)) (ht : Set.range t = Set.range f ∪ Set.range s)
    (hD : Contact.Generic (fun z => ∀ i, n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i)))) :
    ∃ (l : Fin m → Fin (expected a b c)), (∀ o, l o ∈ Set.range t) ∧
      Contact.Generic (fun z : Marks (expected a b c) a b c → ℂ =>
        ∃ V : Fin m → PairIndex a b → ℂ,
        (∀ o, V o ∈ radical z (eval z ∘ T) (l o)) ∧
        LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z t).mkQ
          (pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b (V o))))) := by
  have hr := strict_long_second_axis_room133 h hlong
  apply trueMixedSelection141 T hTc w hw hk hwitness h.ordered₁ hr ha hb hsize f s hsep t ht
  exact actualFullOwnerStrict142 h T hT f (by omega) hr hd hD

#print axioms actualMixedFromHessian142
end
end RectangularH3.FortyEight.Mixed
