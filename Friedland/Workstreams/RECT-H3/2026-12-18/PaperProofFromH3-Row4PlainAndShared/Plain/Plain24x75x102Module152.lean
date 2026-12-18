import PlainChecker152

/-! Pinned literal plain residual (24,75,102); typed packet data and two
row-wise finite predicates. All geometry is an import. -/
namespace RectangularH3.SmallWide.Case24_75_102
open RectangularH3.SmallWide.PlainChecker152 RectangularH3.EarlyTransport46

def row (i : Fin 24) : Array (Option (Fin 24) × ℕ) :=
  match i.val with
  | 0 => #[(some 20,2), (some 11,1), (some 12,1), (some 7,1), (some 14,1), (some 18,1), (some 22,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | 1 => #[(some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,4)]
  | 2 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2)]
  | 3 => #[(some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,4)]
  | 4 => #[(some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2)]
  | 5 => #[(some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,4)]
  | 6 => #[(some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2)]
  | 7 => #[(some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,4)]
  | 8 => #[(some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2)]
  | 9 => #[(some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,4)]
  | 10 => #[(some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2)]
  | 11 => #[(some 0,2), (some 1,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | 12 => #[(some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,4)]
  | 13 => #[(some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2)]
  | 14 => #[(some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,4)]
  | 15 => #[(some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2)]
  | 16 => #[(some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 23,2), (some 23,2), (some 23,4)]
  | 17 => #[(some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2)]
  | 18 => #[(some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 8,2), (some 8,2), (some 8,4)]
  | 19 => #[(some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2)]
  | 20 => #[(some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 12,2), (some 12,2), (some 12,4)]
  | 21 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,3), (some 8,4)]
  | 22 => #[(some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 19,2), (some 19,4)]
  | 23 => #[(some 8,2), (some 8,2), (some 8,4), (some 12,2), (some 12,4), (some 19,2), (some 19,3), (some 3,2), (some 5,2), (some 9,2), (some 16,3)]
  | _ => #[]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem owner_checked (i : Fin 24) : ownerOK row 75 102 3 i = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem receiver_checked (g : Fin 24) : receiverOK row 75 102 3 g = true := by
  fin_cases g <;> decide +kernel

theorem grid : GridSpan 24 75 102 (expected 24 75 102) :=
  grid_of_plain_decisions row (by decide) (by decide) (by decide) (by decide) 3
    owner_checked receiver_checked

#print axioms grid
end RectangularH3.SmallWide.Case24_75_102
