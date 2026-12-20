import SharedSpineActualNativeAllPure

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Read an annihilator of the same literal contact tensor M as an
actual perturbing form valued in the original radial-annihilator.
The chosen lift gives exactly φ on every P⊗S test. -/
theorem actual_contact_annihilator_original_lift {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y))) :
    let R := radialSpan x y
    let P := LinearMap.range (TensorProduct.curry T)
    let S := P.dualCoannihilator
    ∀ (J : Fin r → Submodule ℂ S)
      (φ : Dual ℂ (P ⊗[ℂ] S)),
      φ ∈ (LinearMap.range (selectedTerm (fun i => (TensorProduct.curry T).rangeRestrict (z i)) J)).dualAnnihilator →
      ∃ Q : P →ₗ[ℂ] Dual ℂ (Pair a b),
        (∀ p, Q p ∈ R.dualAnnihilator) ∧
        (∀ (p : P) (v : S) (u : Pair a b), R.mkQ u = (v : Pair a b ⧸ R) →
          Q p u = φ (p ⊗ₜ[ℂ] v)) ∧
        ∀ (i : Fin r) (v : J i) (u : Pair a b), R.mkQ u = ((v : S) : Pair a b ⧸ R) →
          Q ((TensorProduct.curry T).rangeRestrict (z i)) u = 0 := by
  classical
  let R := radialSpan x y
  let P := LinearMap.range (TensorProduct.curry T)
  let S := P.dualCoannihilator
  dsimp only
  intro J φ hφ
  obtain ⟨g,hg⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let Q : P →ₗ[ℂ] Dual ℂ (Pair a b) :=
    R.mkQ.dualMap.comp (g.dualMap.comp (TensorProduct.curry φ))
  have hQ (p : P) (v : S) (u : Pair a b) (hu : R.mkQ u = (v : Pair a b ⧸ R)) :
      Q p u = φ (p ⊗ₜ[ℂ] v) := by
    change φ (p ⊗ₜ[ℂ] g (R.mkQ u)) = _
    rw [hu,show g (v : Pair a b ⧸ R) = v from LinearMap.congr_fun hg v]
  refine ⟨Q,?_,hQ,?_⟩
  · intro p
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    change (TensorProduct.curry φ) p (g (R.mkQ v)) = 0
    have hz : R.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero (p := R)).mpr hv
    rw [hz,map_zero,map_zero]
  · intro i v u hu
    let F (i : Fin r) := (TensorProduct.curry T).rangeRestrict (z i)
    rw [hQ (F i) (v : S) u hu]
    apply (Submodule.mem_dualAnnihilator _).mp hφ
    let w : ∀ i, J i := Pi.single i v
    refine ⟨w,?_⟩
    rw [selectedTerm_apply,Finset.sum_eq_single i]
    · simp [w,F]
    · intro j _ hji
      simp [w,Pi.single_eq_of_ne hji]
    · simp

#print axioms actual_contact_annihilator_original_lift
end RectangularH3.SharedSpine.Literal
