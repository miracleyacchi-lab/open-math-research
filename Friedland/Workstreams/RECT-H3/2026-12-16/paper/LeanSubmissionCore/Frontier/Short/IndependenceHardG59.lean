import ListOpenG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι] {b : ℕ}

omit [DecidableEq ι] in
theorem selected_independent (s : Finset ι) (p : ι × Fin b → ℂ)
    (h : Function.Surjective (((selectedY s).transpose).map (eval p)).mulVec) :
    LinearIndependent ℂ (fun t : s => fun j => p (t.val,j)) := by
  classical
  let A := (selectedY s).map (eval p)
  have hA : Function.Surjective A.transpose.mulVec := h
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have hBA : B.transpose * A = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
      using congrArg Matrix.transpose hB
  apply Fintype.linearIndependent_iff.mpr
  intro q hq j
  have hz : A.mulVec q = 0 := by
    funext j
    simpa [A,Matrix.mulVec,dotProduct,selectedY,mul_comm] using congrFun hq j
  have hh := congrArg B.transpose.mulVec hz
  rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact congrFun hh j

theorem selected_generic_independent (s : Finset ι) (h : s.card ≤ b) :
    Contact.Generic (fun p : ι × Fin b → ℂ => LinearIndependent ℂ
      (fun t : s => fun j => p (t.val,j))) := by
  classical
  apply Contact.Generic.mono (Contact.generic_surjective ((selectedY s).transpose) ?_)
  · intro p hp
    exact selected_independent s p hp
  · let f : s ↪ Fin b :=
      (Fintype.equivFinOfCardEq (by simp : Fintype.card s = s.card)).toEmbedding.trans
        (Fin.castLEEmb h)
    let p : ι × Fin b → ℂ := fun (t,j) =>
      if ht : t ∈ s then if j=f ⟨t,ht⟩ then 1 else 0 else 0
    refine ⟨p,?_⟩
    intro T
    let q := Function.extend f T (fun _ => 0)
    refine ⟨q,?_⟩
    funext j
    simp [Matrix.mulVec,dotProduct,selectedY,p,j.property,q,Function.Injective.extend_apply f.injective]

theorem selected_generic_all_independent {J : Type*} [Fintype J]
    (s : J → Finset ι) (h : ∀ j, (s j).card ≤ b) :
    Contact.Generic (fun p : ι × Fin b → ℂ => ∀ j,
      LinearIndependent ℂ (fun t : s j => fun k => p (t.val,k))) :=
  Contact.generic_forall (fun j => selected_generic_independent (s j) (h j))
#print axioms selected_generic_all_independent
end
end RectangularH3.G59
