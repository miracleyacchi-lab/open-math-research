import HallDistinctSlotReserve
import PacketGroups
import Mathlib.Data.List.Nodup

open scoped BigOperators
namespace RectangularH3.Packet.HallPilot

set_option maxRecDepth 15000
set_option maxHeartbeats 22000000

def M (i : Fin 25) : ℕ := (#[13,13,14,13,13,14,13,13,14,13,13,14,13,14,13,13,14,13,13,14,13,13,14,13,14] : Array ℕ)[i.val]!
def Off (i : Fin 25) : ℕ := (#[0,13,26,40,53,66,80,93,106,120,133,146,160,173,187,200,213,227,240,253,267,280,293,307,320] : Array ℕ)[i.val]!
def owner (i : Fin 334) : Fin 25 :=
  if i.val<13 then 0 else
  if i.val<26 then 1 else
  if i.val<40 then 2 else
  if i.val<53 then 3 else
  if i.val<66 then 4 else
  if i.val<80 then 5 else
  if i.val<93 then 6 else
  if i.val<106 then 7 else
  if i.val<120 then 8 else
  if i.val<133 then 9 else
  if i.val<146 then 10 else
  if i.val<160 then 11 else
  if i.val<173 then 12 else
  if i.val<187 then 13 else
  if i.val<200 then 14 else
  if i.val<213 then 15 else
  if i.val<227 then 16 else
  if i.val<240 then 17 else
  if i.val<253 then 18 else
  if i.val<267 then 19 else
  if i.val<280 then 20 else
  if i.val<293 then 21 else
  if i.val<307 then 22 else
  if i.val<320 then 23 else 24
def color (i : Fin 334) : Fin 25 :=
  if i.val<6 then 7 else
  if i.val<13 then 20 else
  if i.val<17 then 3 else
  if i.val<23 then 15 else
  if i.val<26 then 21 else
  if i.val<30 then 0 else
  if i.val<40 then 15 else
  if i.val<46 then 1 else
  if i.val<48 then 6 else
  if i.val<53 then 23 else
  if i.val<56 then 3 else
  if i.val<59 then 7 else
  if i.val<66 then 21 else
  if i.val<80 then 7 else
  if i.val<85 then 9 else
  if i.val<91 then 10 else
  if i.val<93 then 13 else
  if i.val<97 then 15 else
  if i.val<106 then 23 else
  if i.val<114 then 3 else
  if i.val<120 then 12 else
  if i.val<131 then 0 else
  if i.val<133 then 22 else
  if i.val<143 then 6 else
  if i.val<146 then 14 else
  if i.val<153 then 14 else
  if i.val<160 then 20 else
  if i.val<170 then 21 else
  if i.val<173 then 24 else
  if i.val<187 then 18 else
  if i.val<189 then 2 else
  if i.val<200 then 17 else
  if i.val<205 then 0 else
  if i.val<213 then 9 else
  if i.val<220 then 1 else
  if i.val<224 then 20 else
  if i.val<227 then 23 else
  if i.val<229 then 8 else
  if i.val<231 then 12 else
  if i.val<240 then 14 else
  if i.val<250 then 1 else
  if i.val<253 then 11 else
  if i.val<259 then 10 else
  if i.val<267 then 12 else
  if i.val<269 then 5 else
  if i.val<271 then 16 else
  if i.val<280 then 19 else
  if i.val<287 then 4 else
  if i.val<293 then 18 else
  if i.val<297 then 6 else
  if i.val<301 then 9 else
  if i.val<307 then 17 else
  if i.val<317 then 4 else
  if i.val<320 then 17 else
  if i.val<323 then 4 else 10
def next (i : Fin 25) : Fin 25 := ⟨(i.val+1)%25,by omega⟩
def prev (i : Fin 25) : Fin 25 := ⟨(i.val+24)%25,by omega⟩
def d (i : Fin 25) : ℕ := M i+M (next i)-25
def K (i : Fin 25) : ℕ := 25-M i

theorem off_bound : ∀ i : Fin 25, Off i+M i≤334 := by decide +kernel
def lab (i : Fin 25) (v : Fin (M i)) : Fin 334 :=
  ⟨Off i+v.val,by have := off_bound i; have := v.isLt; omega⟩
theorem lab_owner : ∀ i v, owner (lab i v)=i := by decide +kernel
theorem lab_same (i : Fin 25) : Function.Injective (lab i) := by
  intro x y h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change Off i+x.val=Off i+y.val at hh
  omega
theorem lab_diff {i j : Fin 25} (hne : i≠j) (v : Fin (M i)) (w : Fin (M j)) :
    lab i v≠lab j w := by
  intro h
  exact hne ((lab_owner i v).symm.trans ((congrArg owner h).trans (lab_owner j w)))
theorem owner_bounds : ∀ k : Fin 334, Off (owner k) ≤ k.val ∧ k.val < Off (owner k)+M (owner k) := by decide +kernel
theorem lab_hit (k : Fin 334) : ∃ v, lab (owner k) v=k := by
  obtain ⟨hl,hu⟩ := owner_bounds k
  refine ⟨⟨k.val-Off (owner k),by omega⟩,?_⟩
  apply Fin.ext
  change Off (owner k)+(k.val-Off (owner k))=k.val
  omega
theorem route_external : ∀ k : Fin 334, owner k ≠ color k ∧ next (owner k) ≠ color k := by decide +kernel
theorem prev_next : ∀ i, next (prev i)=i := by decide +kernel
theorem prev_ne : ∀ i, i≠prev i := by decide +kernel
theorem next_ne : ∀ i, next i≠i := by decide +kernel
theorem mp : ∀ i, M i≤25 := by decide +kernel
theorem body_eq : ∀ i, M i=(25-M (next i))+d i := by decide +kernel

#print axioms owner_bounds
#print axioms route_external
end RectangularH3.Packet.HallPilot
