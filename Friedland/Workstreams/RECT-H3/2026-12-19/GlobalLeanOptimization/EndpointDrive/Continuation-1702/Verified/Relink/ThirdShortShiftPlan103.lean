import ThirdShortThreePackets103
import ThirdCyclicShiftPlan102

namespace RectangularH3.EarlyTransport46

structure ShortLocalPackets103 (M P : Nat) where
  Key : Type
  size : Key → Nat
  start : Key → Nat
  addr : (Σ k, Fin (size k)) ≃ Fin M
  range : ∀ k, P ≤ size k ∧ size k ≤ 2*P-1
  width : ∀ k, size k ≤ 4
  position : ∀ k l, (addr ⟨k,l⟩).val = start k + l.val

def shortLocalPackets103 {M P : Nat} (hM : 6≤M) (hP : P=2 ∨ P=3) :
    ShortLocalPackets103 M P := by
  by_cases hh : P=2
  · subst P
    exact {
      Key := ThirdPacketKey102 M 2
      size := thirdPacketSize102 M 2
      start := thirdPacketStart102 M 2
      addr := thirdPacketPositions102 (by decide) (by omega)
      range := third_packet_sizes102 (by decide)
      width := fun k => ((third_packet_sizes102 (by decide : 0<2) k).2).trans (by decide)
      position := fun k i => third_packet_position_val102 (by decide) (by omega) k i }
  · have hp : P=3 := hP.resolve_left hh
    subst P
    exact {
      Key := ThirdShortKey103 M
      size := thirdShortSize103 M
      start := thirdShortStart103 M
      addr := thirdShortPositions103 hM
      range := fun k => ⟨(third_short_size103 M k).1,(third_short_size103 M k).2.trans (by decide)⟩
      width := fun k => (third_short_size103 M k).2
      position := third_short_position103 hM }

variable {I J : Type} [DecidableEq J]

/-- Physical permutation transport, with every packet of actual width ≤4. -/
def thirdShortShiftPlan103 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (P : J → Nat)
    (ok : I → I → Prop) (hOk : ∀ i, ok i (ρ i)) (hP : ∀ j, P j=2 ∨ P j=3)
    (hM : ∀ i, 6≤M i) (j : J) :
    {x : PhysicalPacketPlan96 (fun i : {i : I // d i=j} => M i.val)
       (thirdShiftQuota102 ρ M d j) (P j) (fun i g => ok i.val g) //
       ∀ p, x.sz p ≤ 4} := by
  let U := {i : I // d i=j}
  let p := fun i : U => shortLocalPackets103 (hM i.val) (hP j)
  let sz := fun (t : Σ i : U, (p i).Key) => (p t.1).size t.2
  let e₁ : (Σ t, Fin (sz t)) ≃ Σ i : U, Σ k : (p i).Key, Fin ((p i).size k) :=
    Equiv.sigmaAssoc (fun i k => Fin ((p i).size k))
  let e₂ : (Σ i : U, Σ k : (p i).Key, Fin ((p i).size k)) ≃ (Σ i : U, Fin (M i.val)) :=
    Equiv.sigmaCongrRight (fun i => (p i).addr)
  let route := thirdShiftRoute102 ρ M d j
  refine ⟨{
    Packet := Σ i : U, (p i).Key
    sz := sz
    dst := fun t => ρ t.1.val
    src := Sigma.fst
    start := fun t => (p t.1).start t.2
    addr := (e₁.trans e₂).trans route.symm
    route := route
    sizes := fun t => Or.inr ((p t.1).range t.2)
    address := ?_
    origin := ?_
    legal := ?_ }, fun t => (p t.1).width t.2⟩
  · intro t i
    rcases t with ⟨u,k⟩
    exact ⟨rfl,(p u).position k i⟩
  · intro t i
    change (route (route.symm ((e₁.trans e₂) ⟨t,i⟩))).1 = t.1
    rw [route.apply_symm_apply]
    rfl
  · intro x
    change ok (ρ.symm x.1) x.1
    simpa only [ρ.apply_symm_apply] using hOk (ρ.symm x.1)

#print axioms thirdShortShiftPlan103
end RectangularH3.EarlyTransport46
