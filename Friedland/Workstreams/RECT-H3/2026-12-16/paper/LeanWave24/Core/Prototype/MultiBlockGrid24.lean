import ProjectedTangent
import MultiBlockSlice23

namespace RectangularH3.MultiBlock23
variable {F : Type*} [CommSemiring F]
variable {a s p q m n : ℕ}

theorem surj_of_local
    (x : Label s p q → Fin a → F) (y : Label s p q → Fin m → F)
    (z : Label s p q → Fin n → F) (h : LocalFull x y z) :
    Function.Surjective (tangentMatrix (packedX x) (packedY y) (packedZ z)).mulVec := by
  intro out
  obtain ⟨A,B,C,heq⟩ := velocity_of_local x y z h out
  let coeff : ArmIndex a (p*m) (q*n) (s*(p*q)) → F := fun (t,u) =>
    match u with
    | .inl i => A t i
    | .inr (.inl b) => B t b
    | .inr (.inr c) => C t c
  refine ⟨coeff, ?_⟩
  funext k
  obtain ⟨i,b,c⟩ := k
  rw [tangentMatrix_action]
  exact heq i b c

theorem existsGridMod_of_local {P : ℕ} [Nontrivial (ZMod P)]
    (x : Label s p q → Fin a → ZMod P) (y : Label s p q → Fin m → ZMod P)
    (z : Label s p q → Fin n → ZMod P) (h : LocalFull x y z) :
    GridSpan a (p*m) (q*n) (s*(p*q)) :=
  grid_of_complex (complexSpan_of_mod_tangent _ _ _ (surj_of_local x y z h))

#print axioms existsGridMod_of_local
end RectangularH3.MultiBlock23
