import SixOneEtaActualEntry
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Complex.Basic
namespace RectangularH3.FirstAxes.SixOne
open Function Polynomial
noncomputable section

def actualSamePacket {L G D : Type*} [DecidableEq G] {J : D → Type*}
    (packet : L → G) (owner : D → L) (nb : (d : D) → J d → L) (j : Sigma J) : Bool :=
  decide (packet (nb j.1 j.2) = packet (owner j.1))

theorem actualPacketSlopeGuards {L G D : Type*} [DecidableEq G] {J : D → Type*}
    (packet : L → G) (owner : D → L) (nb : (d : D) → J d → L)
    (centre : G → ℂ) (node : L → ℂ) (hc : Injective centre) (hn : Injective node)
    (hnb : ∀ d j, nb d j ≠ owner d) :
    let same := actualSamePacket packet owner nb
    let base := centre ∘ packet
    (∀ j, same j = true → base (nb j.1 j.2) - base (owner j.1) = 0) ∧
    (∀ j, (SixOneEta.den (same j) (base (nb j.1 j.2) - base (owner j.1))
      (node (nb j.1 j.2) - node (owner j.1))).eval 0 ≠ 0) := by
  dsimp only
  constructor
  · rintro ⟨d,j⟩ h
    have hp : packet (nb d j) = packet (owner d) := of_decide_eq_true h
    simp [hp]
  · rintro ⟨d,j⟩
    by_cases hp : packet (nb d j) = packet (owner d)
    · simp [actualSamePacket,hp,SixOneEta.den,sub_ne_zero.mpr (fun h => hnb d j (hn h))]
    · simp [actualSamePacket,hp,SixOneEta.den,sub_ne_zero.mpr (fun h => hp (hc h))]

theorem finiteNodeIndices {X : Type*} [Fintype X] : ∃ f : X → ℂ, Injective f := by
  classical
  let e := Fintype.equivFin X
  refine ⟨fun x => ((e x).val : ℂ), fun x y h => e.injective (Fin.ext ?_)⟩
  change ((e x).val : ℂ) = ((e y).val : ℂ) at h
  exact_mod_cast h

theorem finitePacketIndices {L G : Type*} [Fintype L] [Fintype G] :
    (∃ centre : G → ℂ, Injective centre) ∧ (∃ node : L → ℂ, Injective node) :=
  ⟨finiteNodeIndices,finiteNodeIndices⟩

def actualPacketVelocity {L G : Type*} [DecidableEq G] (packet : L → G)
    (speed : L → ℂ) (l : L) (g : G) : ℂ := if g=packet l then speed l else 0

theorem actualPacketVelocity_off {L G D : Type*} [DecidableEq G] {J : D → Type*}
    (packet : L → G) (owner : D → L) (nb : (d : D) → J d → L) (speed : L → ℂ)
    (d : D) (j : J d) (g : G) (hSame : actualSamePacket packet owner nb ⟨d,j⟩ = true)
    (hOff : g ≠ packet (owner d)) :
    actualPacketVelocity packet speed (nb d j) g = actualPacketVelocity packet speed (owner d) g := by
  have hp : packet (nb d j) = packet (owner d) := of_decide_eq_true hSame
  simp [actualPacketVelocity,hp,hOff]

theorem actualPacketVelocity_on {L G D : Type*} [DecidableEq G] {J : D → Type*}
    (packet : L → G) (owner : D → L) (nb : (d : D) → J d → L) (speed : L → ℂ)
    (d : D) (j : J d) (hSame : actualSamePacket packet owner nb ⟨d,j⟩ = true) :
    actualPacketVelocity packet speed (nb d j) (packet (owner d)) -
      actualPacketVelocity packet speed (owner d) (packet (owner d)) =
      speed (nb d j) - speed (owner d) := by
  have hp : packet (nb d j) = packet (owner d) := of_decide_eq_true hSame
  simp [actualPacketVelocity,hp]
end
end RectangularH3.FirstAxes.SixOne
