import BalancedPacket1059
import ThirdShiftRoute102
import EarlyPhysicalPacketPlanCore96

namespace RectangularH3.EarlyTransport46
variable {I J : Type} [DecidableEq J]

/-- A literal single-shift plan: every sender position is used once, all
addresses are contiguous per packet, and every packet has an actual owner. -/
def balancedShiftPhysicalPlan1059 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (P : J → Nat)
    (ok : I → I → Prop) (hOk : ∀ i, ok i (ρ i)) (hP : ∀ j, 0 < P j)
    (hM : ∀ i, P (d i) ≤ M i) (j : J) :
    PhysicalPacketPlan96 (fun i : {i : I // d i=j} => M i.val)
      (thirdShiftQuota102 ρ M d j) (P j) (fun i g => ok i.val g) := by
  let U := {i : I // d i=j}
  let K := fun i : U => BalancedPacketKey1059 (M i.val) (P j)
  let sz := fun (t : Σ i : U, K i) => balancedPacketSize1059 (M t.1.val) (P j) t.2
  let e₁ : (Σ t, Fin (sz t)) ≃ Σ i : U, Σ k : K i, Fin (balancedPacketSize1059 (M i.val) (P j) k) :=
    Equiv.sigmaAssoc (fun i k => Fin (balancedPacketSize1059 (M (i : U).val) (P j) k))
  let e₂ : (Σ i : U, Σ k : K i, Fin (balancedPacketSize1059 (M i.val) (P j) k)) ≃
      (Σ i : U, Fin (M i.val)) :=
    Equiv.sigmaCongrRight (fun i => balancedPacketPositions1059 (hP j) (by simpa only [i.property] using hM i.val))
  let route := thirdShiftRoute102 ρ M d j
  refine {
    Packet := Σ i : U, K i
    sz := sz
    dst := fun t => ρ t.1.val
    src := Sigma.fst
    start := fun t => balancedPacketStart1059 (M t.1.val) (P j) t.2
    addr := (e₁.trans e₂).trans route.symm
    route := route
    sizes := fun t => Or.inr (balanced_packet_sizes1059 (hP j) (by simpa only [t.1.property] using hM t.1.val) t.2)
    address := ?_
    origin := ?_
    legal := ?_ }
  · intro t i
    rcases t with ⟨u,k⟩
    exact ⟨rfl, balanced_packet_position_val1059 (hP j) (by simpa only [u.property] using hM u.val) k i⟩
  · intro t i
    change (route (route.symm ((e₁.trans e₂) ⟨t,i⟩))).1 = t.1
    rw [route.apply_symm_apply]
    rfl
  · intro x
    change ok (ρ.symm x.1) x.1
    simpa only [ρ.apply_symm_apply] using hOk (ρ.symm x.1)

#print axioms balancedShiftPhysicalPlan1059
end RectangularH3.EarlyTransport46
