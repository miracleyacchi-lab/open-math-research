import PacketReceiverChart
import PacketOverflowCommon

/-! The checked receiver charts permit overlapping donor lists between
receivers. Each row must still have a literal unprojected representative. -/
namespace RectangularH3.Packet.VariableReceiver
open Matrix MvPolynomial
noncomputable section
variable {P : Type*} {k e n s : ℕ}

theorem actual_receiver {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : P → ℕ) (Cross : Fin s → Edges M) (q : Raw M n k e → ℂ)
    (hq : Function.Surjective ((productMatrix M Cross).map (eval q)).mulVec)
    (S : Submodule ℂ A) (π : A →ₗ[ℂ] (Fin k × Fin e → ℂ))
    (hker : LinearMap.ker π ≤ S)
    (R : Fin s ⊕ Fin n → A)
    (hR : ∀ i, R i ∈ S)
    (hrep : ∀ i j, π (R j) i = eval q (productMatrix M Cross i j)) :
    S = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨w,hw⟩ := hq (π v)
  let u : A := ∑ j, w j • R j
  have hu : u ∈ S := S.sum_mem fun j _ => S.smul_mem _ (hR j)
  have he : π u = π v := by
    funext i
    rw [← hw,Matrix.mulVec_apply_eq_sum]
    simp only [u,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hrep,
      Matrix.map_apply,mul_comm]
  have hk : v-u ∈ LinearMap.ker π := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  exact (sub_add_cancel v u) ▸ S.add_mem (hker hk) hu

#print axioms actual_receiver
end
end RectangularH3.Packet.VariableReceiver
