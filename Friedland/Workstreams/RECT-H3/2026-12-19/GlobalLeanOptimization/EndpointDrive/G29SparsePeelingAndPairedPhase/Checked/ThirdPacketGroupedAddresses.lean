import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section

/-- Make a dependent address map from an exact count. No order on packet
labels is necessary: the relevant invariant is the incident donor/receiver. -/
def finFromGroupedCounts {I : Type*} [Fintype I] (f : I → Nat) (n : Nat)
    (hn : ∑ i, f i = n) : (Σ i, Fin (f i)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, hn])

/-- Changing traversal order leaves each individual label in its own
donor→receiver group. -/
def swapGroupedAddresses {I G : Type*} (A : I → G → Nat) :
    (Σ g, Σ i, Fin (A i g)) ≃ (Σ i, Σ g, Fin (A i g)) where
  toFun p := ⟨p.2.1, p.1, p.2.2⟩
  invFun p := ⟨p.2.1, p.1, p.2.2⟩
  left_inv := by rintro ⟨g,i,t⟩; rfl
  right_inv := by rintro ⟨i,g,t⟩; rfl

/-- Enumerate grouped real packets by destination, then read the original
donor label. rowSum is literal exhaustion, not a capacity inequality. -/
def groupedPacketRoute {I G : Type*} [Fintype G]
    (A : I → G → Nat) (M : I → Nat) (rowSum : ∀ i, (∑ g, A i g) = M i) :
    (Σ g, Σ i, Fin (A i g)) ≃ (Σ i, Fin (M i)) :=
  (swapGroupedAddresses A).trans
    (Equiv.sigmaCongrRight (fun i => finFromGroupedCounts (A i) (M i) (rowSum i)))

@[simp] theorem groupedPacketRoute_donor {I G : Type*} [Fintype G]
    (A : I → G → Nat) (M : I → Nat) (rowSum : ∀ i, (∑ g, A i g) = M i)
    (g : G) (i : I) (t : Fin (A i g)) :
    (groupedPacketRoute A M rowSum ⟨g,i,t⟩).1 = i := rfl

/-- The complementary packet address stays in the actual receiver frame. -/
def groupedPacketAddress {I G : Type*} [Fintype I]
    (A : I → G → Nat) (Q : G → Nat) (colSum : ∀ g, (∑ i, A i g) = Q g) :
    (Σ g, Σ i, Fin (A i g)) ≃ (Σ g, Fin (Q g)) :=
  Equiv.sigmaCongrRight (fun g => finFromGroupedCounts (fun i => A i g) (Q g) (colSum g))

@[simp] theorem groupedPacketAddress_receiver {I G : Type*} [Fintype I]
    (A : I → G → Nat) (Q : G → Nat) (colSum : ∀ g, (∑ i, A i g) = Q g)
    (g : G) (i : I) (t : Fin (A i g)) :
    (groupedPacketAddress A Q colSum ⟨g,i,t⟩).1 = g := rfl

#print axioms groupedPacketRoute
#print axioms groupedPacketRoute_donor
#print axioms groupedPacketAddress
#print axioms groupedPacketAddress_receiver
end
end RectangularH3.EarlyTransport46
