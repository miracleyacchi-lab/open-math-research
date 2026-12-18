import ElevenScalarPartialInterpolation

namespace RectangularH3.ElevenCore
open Polynomial

theorem root_partition_transverse
    (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (I : Finset (Fin 13)) (hI : I.card = 8) :
    Function.Surjective (fun d : (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      scalarEvaluation z
        (scalarProduct d.1 (fun i => (rootFactor Iᶜ z).coeff i.val) +
         scalarProduct (fun i => (rootFactor I z).coeff i.val) d.2)) := by
  classical
  have hc : Iᶜ.card = 5 := by
    rw [Finset.card_compl, hI]
    decide
  have hx : (rootFactor I z).natDegree < 9 := by
    have h := rootFactor_degree_le I z
    omega
  have hy : (rootFactor Iᶜ z).natDegree < 6 := by
    have h := rootFactor_degree_le Iᶜ z
    omega
  apply scalar_transverse_of_partition z hz _ _ I hI
  · intro j hj
    rw [bounded_coeff_eval 9 _ hx]
    exact (rootFactor_zero_iff I z hz j).mpr hj
  · intro j hj
    rw [bounded_coeff_eval 6 _ hy]
    exact (rootFactor_zero_iff Iᶜ z hz j).mpr (Finset.mem_compl.mpr hj)
  · intro j hj
    rw [bounded_coeff_eval 6 _ hy]
    intro he
    exact (Finset.mem_compl.mp ((rootFactor_zero_iff Iᶜ z hz j).mp he)) hj
  · intro j hj
    rw [bounded_coeff_eval 9 _ hx]
    exact fun he => hj ((rootFactor_zero_iff I z hz j).mp he)

theorem original_scalar_transverse
    (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    Function.Surjective (fun d : (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      scalarEvaluation z
        (scalarProduct d.1 (fun i => (rootFactor rightNodes z).coeff i.val) +
         scalarProduct (fun i => (rootFactor leftNodes z).coeff i.val) d.2)) := by
  have he : leftNodesᶜ = rightNodes := by decide
  simpa only [he] using root_partition_transverse z hz leftNodes node_partition.2.2.1

#print axioms root_partition_transverse
end RectangularH3.ElevenCore
