import EarlyMixedReceiverRank97
import PacketCharts

namespace RectangularH3.EarlyTransport46

open Matrix Filter Topology
open Packet
open Centered.AmbientCharge

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J] {σ : Type*}

/-- The common-open step for the literal mixed-stage construction.
One raw parameter tuple supplies both actual factors, all quotient charts,
and all supported rows. Local chart proofs may use different coordinate
specializations; their conclusions at the common point are rank conditions,
not the special coordinate identities used to construct the minors. -/
theorem grid_of_common_mixed_rank_chart97
    (x f : ListOf r a)
    (s d : Fin r → ℂ) (order : Fin r → ℕ) (Vplain Vfill : ListOf r a)
    (hord : Function.Injective order) (p : Plan J x f s)
    (y : (σ → ℂ) → ListOf r b) (z : (σ → ℂ) → ListOf r c)
    (m t : Fin a → ℕ)
    (own : ∀ g, Fin (m g) → Fin r) (top : ∀ g, Fin (t g) → Fin r)
    (hown : ∀ g i, x (own g i) = Pi.single g 1)
    (F : (σ → ℂ) → ∀ g, Matrix (Fin b) (Fin (b-m g)) ℂ)
    (G : (σ → ℂ) → ∀ g, Matrix (Fin c) (Fin (c-t g)) ℂ)
    (T : Fin a → Type*) [∀ g, Fintype (T g)]
    (row : (σ → ℂ) → ∀ g, T g → Ambient a b c)
    (ready : ∀ g : Fin a, Chart (fun w =>
      QuotientSplit (labelRows (y w) (own g)) (F w g) ∧
      QuotientSplit (labelRows (z w) (top g)) (G w g) ∧
      (∀ i, x (top g i) = Pi.single g 1 ∨
        ∃ (n : ℕ) (don : Fin n → J), (∀ j, p.eval (don j) = top g i) ∧
          f (top g i) = Pi.single g 1 ∧ Function.Surjective
            (fun B : Fin n → ℂ => vecMul B (labelRows (y w) (fun j => p.mid (don j)) * F w g))) ∧
      (∀ j, row w g j ∈ mixedCore x (y w) (z w) f d order Vplain Vfill) ∧
      (∀ j, jointProj (fun k => (F w k)ᵀ) (fun k => (G w k)ᵀ) (row w g j) ∈ blockSupported g) ∧
      Function.Surjective (fun v : T g → ℂ => vecMul v
        (Matrix.of (fun j (q : Fin (b-m g) × Fin (c-t g)) =>
          jointProj (fun k => (F w k)ᵀ) (fun k => (G w k)ᵀ) (row w g j) ⟨g,q⟩))))) :
    GridSpan a b c r := by
  obtain ⟨w,h⟩ := (Chart.all ready).ex
  exact grid_of_genuine_mixed_rank97 x (y w) (z w) f s d order Vplain Vfill hord p m t own top hown
    (F w) (G w)
    (fun g => (h g).1) (fun g => (h g).2.1) (fun g => (h g).2.2.1)
    T (row w) (fun g => (h g).2.2.2.1) (fun g => (h g).2.2.2.2.1) (fun g => (h g).2.2.2.2.2)

#print axioms grid_of_common_mixed_rank_chart97
end
end RectangularH3.EarlyTransport46
