import CenteredAbstractFront104
import CenteredIncoming105

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- Paper form: one real owner lies at each slot; third-axis pivot lists
may additionally use incoming labels whose full-pivot map is onto. -/
theorem grid_of_actual_plan_owners
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (q d : Fin r → ℂ) (V : Packet.ListOf r a)
    (p : Packet.Plan J x f q)
    (s t : Fin a → ℕ)
    (L : ∀ g, Fin (s g) → Fin r) (N : ∀ g, Fin (t g) → Fin r)
    (hL : ∀ g i, x (L g i) = Pi.single g 1)
    (F : ∀ g, Matrix (Fin b) (Fin (b-s g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-t g)) ℂ)
    (hf : ∀ g, Packet.QuotientSplit (labelRows y (L g)) (F g))
    (hg : ∀ g, Packet.QuotientSplit (labelRows z (N g)) (G g))
    (hN : ∀ g i, x (N g i) = Pi.single g 1 ∨
      ∃ (n : ℕ) (don : Fin n → J), (∀ j, p.eval (don j)=N g i) ∧
        f (N g i) = Pi.single g 1 ∧ Function.Surjective
          (fun B : Fin n → ℂ => vecMul B (labelRows y (fun j => p.mid (don j)) * F g)))
    (residual : (Packet.separated x y z f q V d).map
      (jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ))=⊤) :
    GridSpan a b c r := by
  let S := Packet.front x y z f q p
  have own : ∀ g i w, Packet.box (Pi.single g 1) (y (L g i)) w ∈ S := by
    intro g i w
    rw [←hL g i]
    exact (le_sup_left : Packet.tangentRows x y z ≤ S) (Packet.last_mem x y z (L g i) w)
  have all : ∀ g i v, Packet.box (Pi.single g 1) v (z (N g i)) ∈ S := by
    intro g i v
    rcases hN g i with h | ⟨n,don,he,hk,ho⟩
    · rw [←h]
      exact (le_sup_left : Packet.tangentRows x y z ≤ S) (Packet.middle_mem x y z (N g i) v)
    · exact incoming_arm_of_onto x y z f q p g (N g i) (L g) (hL g) don he hk (F g) (hf g) ho v
  exact grid_of_common_receiving _ _ x y z f q d V
    ((global_front_of_arms S y z s t L N own all F G hf hg).trans
      (Packet.front_separated x y z f q V p d)) residual

#print axioms grid_of_actual_plan_owners
end
end RectangularH3.Centered.AmbientCharge
