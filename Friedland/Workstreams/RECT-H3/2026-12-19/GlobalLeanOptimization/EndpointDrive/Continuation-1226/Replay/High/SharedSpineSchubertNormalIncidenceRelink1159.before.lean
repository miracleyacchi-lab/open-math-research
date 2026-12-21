import SharedSpineSchubertIncidenceRelink1159
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SharedSpine
open Matrix Module
theorem schubert_dual_intersection_dimension
    {K X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (T G : Submodule K X) :
    finrank K (T.dualAnnihilator ⊓ G.dualAnnihilator : Submodule K (Dual K X)) +
      finrank K T + finrank K G = finrank K X + finrank K (T ⊓ G : Submodule K X) := by
  rw [← Submodule.dualAnnihilator_sup_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq T G
  have h' := Subspace.finrank_add_finrank_dualAnnihilator_eq (T ⊔ G)
  omega

/-- Work directly on the physically prescribed normal frames. The incidence
required by contact forces evaluation zero on exactly these frames, without any
choice of or rational conversion to full primal tangent frames. -/
theorem schubert_common_normal_incidence_polynomial
    {K I E H P S W B L X : Type} [Field K]
    [Fintype I] [Fintype E] [Fintype H] [Fintype P] [Fintype S] [Fintype W] [Fintype B] [Fintype L]
    [DecidableEq E] [DecidableEq H] [DecidableEq P] [DecidableEq S] [DecidableEq W]
    [DecidableEq B] [DecidableEq L] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (e : Dual K X ≃ₗ[K] (E → K))
    (hE : Fintype.card E = Fintype.card H + Fintype.card P)
    (hP : Fintype.card P = Fintype.card S + Fintype.card W)
    (hR : Fintype.card W + Fintype.card H = Fintype.card B + Fintype.card L)
    (hc : Fintype.card H * Fintype.card P < Fintype.card I * (Fintype.card H - Fintype.card B) * Fintype.card S) :
    ∃ Q : MvPolynomial (I × E × (S ⊕ B)) K, Q ≠ 0 ∧
      ∀ (A : I → Matrix E (S ⊕ B) K) (T : I → Submodule K X),
        (∀ i, Function.Injective (A i).mulVec) →
        (∀ i, finrank K (T i) = Fintype.card L) →
        (∀ i, LinearMap.range (A i).mulVecLin = (T i).dualAnnihilator.map e.toLinearMap) →
        (∃ G : Submodule K X, finrank K G = Fintype.card H ∧
           ∀ i, Fintype.card H - Fintype.card B ≤ finrank K ((T i) ⊓ G : Submodule K X)) →
        MvPolynomial.eval (fun t => A t.1 t.2.1 t.2.2) Q = 0 := by
  have hc' : Fintype.card P * Fintype.card H <
      Fintype.card I * Fintype.card S * (Fintype.card H - Fintype.card B) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hc
  obtain ⟨Q,hQ,hbad⟩ := schubert_common_incidence_polynomial (K:=K) (I:=I)
    (E:=E) (H:=P) (P:=H) (R:=S) (U:=W) (V:=B) (W:=L) (by omega) hP hR hc'
  refine ⟨Q,hQ,?_⟩
  rintro A T hA hL hAT ⟨G,hG,hTG⟩
  have hX : finrank K X = Fintype.card E := by
    rw [← Subspace.dual_finrank_eq, e.finrank_eq, Module.finrank_pi]
  refine hbad A hA ⟨G.dualAnnihilator.map e.toLinearMap, ?_, ?_⟩
  · rw [e.finrank_map_eq]
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq G
    omega
  · intro i
    rw [hAT i, ← Submodule.map_inf e.toLinearMap e.injective, e.finrank_map_eq, inf_comm]
    have hi := schubert_dual_intersection_dimension (T i) G
    rw [hL i,hG,hX] at hi
    have hit := hTG i
    omega
#print axioms schubert_common_normal_incidence_polynomial
end RectangularH3.SharedSpine
