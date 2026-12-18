import ElevenScalarCoefficient

namespace RectangularH3.ElevenCore
open Polynomial

def leftNodes : Finset (Fin 13) := Finset.univ.filter (fun i => i.val < 8)
def rightNodes : Finset (Fin 13) := Finset.univ.filter (fun i => 8 ≤ i.val)

theorem node_partition : Disjoint leftNodes rightNodes ∧
    leftNodes ∪ rightNodes = Finset.univ ∧
    leftNodes.card = 8 ∧ rightNodes.card = 5 := by decide

noncomputable def originalScalar (z : Fin 13 → ℂ) :=
  polynomialProduct (rootFactor leftNodes z) (rootFactor rightNodes z)

noncomputable def swappedScalar (z : Fin 13 → ℂ)
    (i : {i // i ∈ leftNodes}) (j : {j // j ∈ rightNodes}) :=
  polynomialProduct (swapLeft z leftNodes i.val j.val)
    (swapRight z rightNodes i.val j.val)

theorem swappedScalar_degrees (z : Fin 13 → ℂ)
    (i : {i // i ∈ leftNodes}) (j : {j // j ∈ rightNodes}) :
    (swapLeft z leftNodes i.val j.val).natDegree < 9 ∧
    (swapRight z rightNodes i.val j.val).natDegree < 6 := by
  have hd := node_partition.1
  have hj : j.val ∉ leftNodes := fun h => Finset.disjoint_left.mp hd h j.property
  have hi : i.val ∉ rightNodes := fun h => Finset.disjoint_left.mp hd i.property h
  constructor
  · unfold swapLeft
    have h := rootFactor_degree_le (insert j.val (leftNodes.erase i.val)) z
    rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem i.property, node_partition.2.2.1] at h
    omega
  · unfold swapRight
    have h := rootFactor_degree_le (insert i.val (rightNodes.erase j.val)) z
    rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem j.property, node_partition.2.2.2] at h
    omega

theorem swappedScalar_kernel (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (i : {i // i ∈ leftNodes}) (j : {j // j ∈ rightNodes}) :
    scalarEvaluation z (swappedScalar z i j) = 0 := by
  apply polynomialProduct_kernel z _ _ (swappedScalar_degrees z i j).1
    (swappedScalar_degrees z i j).2
  exact swapped_product_vanishes z hz leftNodes rightNodes
    node_partition.2.1 i.val j.val i.property j.property

theorem swappedScalar_cross (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (i u : {i // i ∈ leftNodes}) (j v : {j // j ∈ rightNodes}) :
    crossEvaluation (z u.val) (z v.val) (swappedScalar z i j) ≠ 0 ↔
      u = i ∧ v = j := by
  rw [swappedScalar, polynomialProduct_cross _ _
    (swappedScalar_degrees z i j).1 (swappedScalar_degrees z i j).2]
  rw [swapped_cross_separation z hz leftNodes rightNodes node_partition.1
    i.val j.val u.val v.val i.property j.property u.property v.property]
  simp [Subtype.ext_iff]

end RectangularH3.ElevenCore
