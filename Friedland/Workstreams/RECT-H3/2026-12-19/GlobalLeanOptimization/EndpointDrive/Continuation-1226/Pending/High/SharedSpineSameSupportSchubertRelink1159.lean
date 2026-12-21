import SharedSpineSchubertNormalIncidenceRelink1159
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SharedSpine
open Module LinearMap
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- Use the paper's literal P_i=P∩K_i and s=dim P_i. This avoids an
external bound on a separate tangent-evaluation model. -/
theorem same_support_schubert_plane_of_local_support
    {k E p H L w m j s : ℕ} (T : Fin k → Submodule K X)
    (P : Submodule K (Dual K X))
    (hX : finrank K X = E) (hP : finrank K P = p) (hE : E = p+H)
    (hT : ∀ i, finrank K (T i) = L)
    (hPi : ∀ i, finrank K (P ⊓ (T i).dualAnnihilator : Submodule K (Dual K X)) = s)
    (hps : p = w+s) (hdepth : L = w+m+j) :
    finrank K P.dualCoannihilator = H ∧
      ∀ i, m+j = finrank K (T i ⊓ P.dualCoannihilator : Submodule K X) := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq P
  have hG : finrank K P.dualCoannihilator = H := by omega
  refine ⟨hG,?_⟩
  intro i
  have hi := schubert_dual_intersection_dimension (T i) P.dualCoannihilator
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq, inf_comm (T i).dualAnnihilator,
    hPi i, hT i, hG, hX] at hi
  omega

#print axioms same_support_schubert_plane_of_local_support
end RectangularH3.SharedSpine
