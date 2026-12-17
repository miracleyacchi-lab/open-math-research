import NearDonorActual133
import NearCyclicGate133

/-! This is the successful-pure-gate implication: a checked common
shift interval together with NEAR12 (2) produces one literal donor
roster and complementary token choice at every cyclic vertex. -/
namespace RectangularH3.SmallWide.Near133
open scoped BigOperators

theorem construct_cyclic_donors {n : ℕ} (M d w : Fin (n+1) → ℕ)
    (δ : Fin (n+1) → ℤ) (zeroSum : ∑ i, δ i = 0)
    (intersection : ∀ i j, 2-inclusivePrefix δ i ≤
      ((M j*d j : ℕ):ℤ)-2-inclusivePrefix δ j)
    (hd : ∀ i, 2 ≤ d i) (hw : ∀ i, d i+2 ≤ w i)
    (hM : ∀ i, 2*d i+3 ≤ M i)
    (hfit : ∀ i, (M i-(2*d i+3)) ⌈/⌉ (w i) ≤ (M i-(2*d i+3))/(d i+1)) :
    ∃ y : Fin (n+1) → ℕ,
      (∀ i, 2 ≤ y i ∧ y i+2 ≤ M i*d i) ∧
      (∀ i, (y i:ℤ)-y ((finRotate (n+1)).symm i) = δ i) ∧
      Nonempty (∀ i, DonorPacketPlan (d i) (w i) (M i) (y i)) := by
  classical
  obtain ⟨v,hv,hdiff⟩ := certified_shift δ (fun _ => 2)
    (fun j => ((M j*d j : ℕ):ℤ)-2) zeroSum intersection
  let y i := (v i).toNat
  have he (i : Fin (n+1)) : (y i : ℤ) = v i :=
    Int.toNat_of_nonneg (by have hh := (hv i).1; omega)
  have hex (i : Fin (n+1)) : 2 ≤ y i ∧ y i+2 ≤ M i*d i := by
    have hh := hv i
    have hy := he i
    omega
  refine ⟨y,hex,?_,⟨fun i => Classical.choice
    (donor_packets_of_scalar (hd i) (hw i) (hM i) (hfit i) (hex i).1 (hex i).2)⟩⟩
  intro i
  rw [he,he]
  exact hdiff i

#print axioms construct_cyclic_donors
end RectangularH3.SmallWide.Near133
