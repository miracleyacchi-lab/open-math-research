import PacketLowerAtlas

/-! Count the divisible keys and the excluded ones by exact natural recursion.
This is accounting only. No geometry lemma depends on this file. -/
namespace RectangularH3.Packet.Atlas

def total (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p n + total p n

def countAt (a : Nat) (skip : Bool) : Nat :=
  total (fun i =>
    let b := a+i
    let l := a+b-2
    total (fun j =>
      let c := l+5+j
      if rank a b c % a == 0 && (!skip || !hard a b c) then 1 else 0)
      (l-10)) (65-a)

def population (skip : Bool) : Nat :=
  total (fun i => countAt (13+i) skip) 12

set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

theorem total_keys : population false = 1644 := by decide +kernel
theorem covered_keys : population true = 1639 := by decide +kernel

#print axioms total_keys
#print axioms covered_keys

end RectangularH3.Packet.Atlas
