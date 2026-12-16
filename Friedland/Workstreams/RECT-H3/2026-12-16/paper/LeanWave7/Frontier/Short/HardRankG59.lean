import HardRowsG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}

theorem surj_matrix_of_card {I J : Type*} [Fintype I] [Fintype J]
    (h : Fintype.card I ≤ Fintype.card J) :
    ∃ M : Matrix I J ℂ, Function.Surjective M.mulVec := by
  classical
  let E := (Fintype.equivFin I).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin J).symm.toEmbedding)
  let M : Matrix I J ℂ := fun i j => if j = E i then 1 else 0
  refine ⟨M,?_⟩
  intro t
  refine ⟨Function.extend E t (fun _ => 0),?_⟩
  funext i
  simp [M,Matrix.mulVec,dotProduct,Function.Injective.extend_apply E.injective]

theorem inj_from_transpose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ)
    (h : Function.Surjective M.transpose.mulVec) :
    Function.Injective M.mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  have hh : B.transpose * M = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
      using congrArg Matrix.transpose hB
  intro x y he
  have hv := congrArg B.transpose.mulVec he
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hh,Matrix.one_mulVec,Matrix.one_mulVec] at hv

theorem hard_high_generic {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (i k : Fin a)
    (h : Fintype.card (Fin (b-Fintype.card I) ⊕ Fin (c-Fintype.card J)) ≤ Fintype.card (Diff i k)) :
    Contact.Generic (fun p : TiltPar a b c → ℂ =>
      Function.Surjective ((hardMatrix y z hy hz i k).map (eval p)).mulVec) := by
  apply Contact.generic_surjective
  obtain ⟨M,hM⟩ := surj_matrix_of_card h
  obtain ⟨p,hp⟩ := hardMatrix_any y z hy hz i k M
  exact ⟨p,hp.symm ▸ hM⟩

theorem hard_low_generic {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (i k : Fin a)
    (h : Fintype.card (Diff i k) ≤ Fintype.card (Fin (b-Fintype.card I) ⊕ Fin (c-Fintype.card J))) :
    Contact.Generic (fun p : TiltPar a b c → ℂ =>
      Function.Injective ((hardMatrix y z hy hz i k).map (eval p)).mulVec) := by
  let M := hardMatrix y z hy hz i k
  have H : Contact.Generic (fun p : TiltPar a b c → ℂ =>
      Function.Surjective (M.transpose.map (eval p)).mulVec) := by
    apply Contact.generic_surjective
    obtain ⟨N,hN⟩ := surj_matrix_of_card h
    obtain ⟨p,hp⟩ := hardMatrix_any y z hy hz i k N.transpose
    refine ⟨p,?_⟩
    change Function.Surjective (((hardMatrix y z hy hz i k).transpose).map (eval p)).mulVec
    rw [Matrix.transpose_map,hp,Matrix.transpose_transpose]
    exact hN
  exact Contact.Generic.mono H fun p hp => inj_from_transpose _ hp
#print axioms hard_high_generic
#print axioms hard_low_generic
end
end RectangularH3.G59
