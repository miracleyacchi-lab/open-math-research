import ProjectedTangent
import SymmetricBlockSlice

namespace RectangularH3.SymmetricBlocks

variable {F : Type*} [CommSemiring F]
variable {a p q m n : ℕ}

theorem surj_of_local
    (x : Label p q → Fin a → F) (y : Label p q → Fin m → F)
    (z : Label p q → Fin n → F) (h : LocalFull x y z) :
    Function.Surjective (tangentMatrix (packedX x) (packedY y) (packedZ z)).mulVec := by
  intro out
  obtain ⟨A,B,C,heq⟩ := velocity_of_local x y z h out
  let coeff : ArmIndex a (p*m) (q*n) (p*q) → F := fun (t,s) =>
    match s with
    | .inl u => A t u
    | .inr (.inl b) => B t b
    | .inr (.inr c) => C t c
  refine ⟨coeff, ?_⟩
  funext k
  obtain ⟨u,b,c⟩ := k
  rw [tangentMatrix_action]
  exact heq u b c

theorem existsGridMod_of_local {P : ℕ} [Nontrivial (ZMod P)]
    (x : Label p q → Fin a → ZMod P) (y : Label p q → Fin m → ZMod P)
    (z : Label p q → Fin n → ZMod P) (h : LocalFull x y z) :
    GridSpan a (p*m) (q*n) (p*q) :=
  grid_of_complex (complexSpan_of_mod_tangent _ _ _ (surj_of_local x y z h))

#print axioms surj_of_local
#print axioms existsGridMod_of_local

end RectangularH3.SymmetricBlocks

