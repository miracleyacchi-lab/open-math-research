import OuterNearSlots46
import SmallWidePackets66
import Lean.Elab.Tactic.Omega

namespace RectangularH3.SmallWide
open RectangularH3.PaperOuter44.Labels

abbrev PacketLabels (p q e : Nat) := Sum (Fin p) (Sum (Fin q) (Fin e))

/-- The original owner labels, neither duplicated nor extended. -/
def slotRoster {M p q e : Nat} (h : M=p+(q+e)) :
    SlotIso (Fin M) (PacketLabels p q e) :=
  (castSlots h).comp ((splitFin p (q+e)).comp
    ((SlotIso.refl (Fin p)).sumCongr (splitFin q e)))

/-- At r=0 the exceptional label is absent but the two auxiliary
kernel summands both have positive size, exactly the WIDE convention. -/
def leftKernelSize (d r : ℤ) : ℤ := if r=0 then 1 else d-r
def rightKernelSize (d r : ℤ) : ℤ := if r=0 then d-1 else r

theorem kernelSizes (d r : ℤ) (hd : 2≤d) (hr : 0≤r) (h : r<d) :
    1≤leftKernelSize d r ∧ 1≤rightKernelSize d r ∧
    leftKernelSize d r+rightKernelSize d r=d := by
  by_cases zr : r=0
  · simp only [leftKernelSize,rightKernelSize,if_pos zr]
    omega
  · simp only [leftKernelSize,rightKernelSize,if_neg zr]
    omega

/-- Convert the checked integer slots to a genuine partition of Fin M.
For r=0, Fin e is empty; the auxiliary dimensions create no label. -/
theorem actual_slot_roster (m M y d P : ℤ)
    (hd : 2≤d) (hP : 1≤P) (hm : m≤M) (hM : M≤m+1)
    (low : d*P≤y) (high : y≤d*(m-P)) :
    let p := (packetPrimary M y d).toNat
    let q := (y/d).toNat
    let e := (packetExtra y d).toNat
    Nonempty (SlotIso (Fin M.toNat) (PacketLabels p q e)) ∧
      (e=0 ↔ y%d=0) ∧
      1≤leftKernelSize d (y%d) ∧ 1≤rightKernelSize d (y%d) ∧
      leftKernelSize d (y%d)+rightKernelSize d (y%d)=d := by
  dsimp only
  obtain ⟨hq,_,hp,_,hr,hr',_,_⟩ := exact_packet_slots m M y d P (by omega) hm hM low high
  have ex : (packetExtra y d).toNat=0 ↔ y%d=0 := by
    by_cases h : y%d=0 <;> simp [packetExtra,h]
  have sum : M.toNat=(packetPrimary M y d).toNat+((y/d).toNat+(packetExtra y d).toNat) := by
    have he : 0≤packetExtra y d := by unfold packetExtra; split <;> decide
    have raw : packetPrimary M y d+y/d+packetExtra y d=M := by unfold packetPrimary; omega
    omega
  exact ⟨⟨slotRoster sum⟩,ex,kernelSizes d (y%d) hd hr hr'⟩

#print axioms actual_slot_roster
end RectangularH3.SmallWide
