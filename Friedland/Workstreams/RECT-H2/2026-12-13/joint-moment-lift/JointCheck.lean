import RectJoint
open scoped Nat BigOperators
namespace RectOfficial
def H2 : Prop := ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))
theorem exact_statement : H2 = ResearchVerification.Friedland.RectH2.H2Exact := rfl
#print axioms exact_statement
end RectOfficial

#print axioms ResearchVerification.Friedland.RectH2.BinaryDetector.regular
#print axioms ResearchVerification.Friedland.RectH2.BinaryDetector.global_one_zero
#print axioms ResearchVerification.Friedland.RectH2.BinaryDetector.all_unequal
#print axioms ResearchVerification.Friedland.RectH2.DirectCapacity.balanced_capacity
#print axioms ResearchVerification.Friedland.RectH2.DirectCapacity.equal_capacity
#print axioms ResearchVerification.Friedland.RectH2.DirectCapacity.narrow_capacity
#print axioms ResearchVerification.Friedland.RectH2.DirectCapacity.exact_of_repair_gates
#print axioms ResearchVerification.Friedland.RectH2.AlignedSingleProduct.restricted_pole
#print axioms ResearchVerification.Friedland.RectH2.DenseSupportWitness.binary_selected_witness
#print axioms ResearchVerification.Friedland.RectH2.SelectedPole.direct
#print axioms ResearchVerification.Friedland.RectH2.SelectedPole.local_fit
#print axioms ResearchVerification.Friedland.RectH2.SelectedPole.exact_of_product_gates
open ResearchVerification.Friedland.RectH2
#print axioms ActualGenericCompletion.joint_rank
#print axioms ActualGenericCompletion.joint_tests
#print axioms PoleRepairLift.spans_of_free_poles
#print axioms AlignedSingleProduct.spans_of_joint_chart
#print axioms JointWitness.of_data
#print axioms JointWitness.full
#print axioms JointWitness.exact_of_joint
#check JointWitness.exact_of_joint
