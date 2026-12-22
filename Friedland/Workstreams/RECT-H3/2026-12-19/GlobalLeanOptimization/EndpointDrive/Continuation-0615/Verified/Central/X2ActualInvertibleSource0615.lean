import X2ActualSourceShear0534
namespace RectangularH3.X2
open Matrix
variable {K B T J A D U E H V₁ V₂ V₃ N : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
local notation "F" => (B⊕T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

/-- Consume a genuine invertible extra deformation and fix the source
basic vectors. The inverse also fixes each basic-supported vector.
The literal cofactor realization preserves the marked W and W′ source. -/
theorem x2_actual_invertible_source0615
    (t : Slot→K) (star : Option T) (e : F≃A⊕(D⊕U)⊕E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (C : Matrix F F K) (hC : C.det≠0)
    (hFix : ∀ v:F→K,(∀ q:T,v (.inr q)=0)→C.mulVec v=v)
    (hS : (x2MixedOwnerSource0338 t star e).det≠0) :
    ∃ t' : Slot→K,
      (∀ l,t' (.slope l)=t (.slope l)) ∧
      (∀ l,t' (.speed l)=t (.speed l)) ∧
      (∀ l j,t' (.third l j)=t (.third l j)) ∧
      (∀ b a,t' (.w b a)=t (.w b a)) ∧
      (∀ a d,t' (.wp a d)=t (.wp a d)) ∧
      (∀ a c,t' (.wc a c)=t (.wc a c)) ∧ t' .anchor=t .anchor ∧
      (x2MixedOwnerSource0338 t' star e).det≠0 ∧
      cotypeMixedOwnerFrame2253 t' star e Next Out Own=
        cotypeMixedOwnerFrame2253 t star e Next Out Own * C := by
  classical
  have hUnit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have hInv : C*C⁻¹=1 := Matrix.mul_nonsing_inv _ hUnit
  have hInv' : C⁻¹*C=1 := Matrix.nonsing_inv_mul _ hUnit
  have hFix' (v:F→K) (hv:∀q:T,v (.inr q)=0) : C⁻¹.mulVec v=v := by
    calc
      C⁻¹.mulVec v = C⁻¹.mulVec (C.mulVec v) := by rw [hFix v hv]
      _ = v := by rw [Matrix.mulVec_mulVec,hInv',Matrix.one_mulVec]
  exact x2_actual_source_shear0534 t star e Next Out Own C C⁻¹ hInv hFix' hS
#print axioms x2_actual_invertible_source0615
end RectangularH3.X2
