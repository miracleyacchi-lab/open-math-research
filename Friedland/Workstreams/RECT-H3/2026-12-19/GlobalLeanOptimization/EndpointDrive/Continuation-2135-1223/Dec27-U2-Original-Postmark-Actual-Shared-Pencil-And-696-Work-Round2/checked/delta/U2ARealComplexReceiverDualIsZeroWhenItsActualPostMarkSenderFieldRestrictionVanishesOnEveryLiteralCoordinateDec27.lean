import Mathlib.LinearAlgebra.StdBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
namespace RectangularH3.Gale
open Module LinearMap IntermediateField
noncomputable section

/-- A receiver dual is still a genuinely complex one even though its
equations (13),(14) were costed over the smaller post-mark sender field.
Test its actual coordinate columns, not an additional spanning hypothesis. -/
theorem u2_the_real_ambient_receiver_dual_on_a_full_quotient_coordinate_array_is_zero_if_its_restriction_to_the_sender_field_coordinate_array_is_zero_dec27
    {B L:Type}[Field B][Field L][Algebra B L](K:IntermediateField B L){q:ℕ}
    (ell:(Fin q→L)→ₗ[L]L)
    (zero:∀x:Fin q→K,ell (fun j=>(x j:L))=0):ell=0:=by
  classical
  apply (Pi.basisFun L (Fin q)).ext
  intro i
  have h:=zero (Pi.single i (1:K))
  have same:(fun j:Fin q=>(((Pi.single i (1:K):Fin q→K) j):L))=
      Pi.basisFun L (Fin q) i:=by
    ext j
    by_cases hji:j=i
    · subst j;simp [Pi.basisFun_apply]
    · simp [Pi.basisFun_apply,hji]
  rw [same] at h
  exact h
end
end RectangularH3.Gale
