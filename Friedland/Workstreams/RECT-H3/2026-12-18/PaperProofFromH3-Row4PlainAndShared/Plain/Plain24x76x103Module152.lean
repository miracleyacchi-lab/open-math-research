import PlainChecker152

/-! Pinned literal plain residual (24,76,103); typed packet data and two
row-wise finite predicates. All geometry is an import. -/
namespace RectangularH3.SmallWide.Case24_76_103
open RectangularH3.SmallWide.PlainChecker152 RectangularH3.EarlyTransport46

def row (i : Fin 24) : Array (Option (Fin 24) × ℕ) :=
  match i.val with
  | 0 => #[(some 4,1), (some 4,1), (some 18,1), (some 18,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | 1 => #[(some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2)]
  | 2 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2)]
  | 3 => #[(some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,3), (some 6,4)]
  | 4 => #[(some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,3), (some 8,4)]
  | 5 => #[(some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,3), (some 10,4)]
  | 6 => #[(some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,3), (some 12,4)]
  | 7 => #[(some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,3), (some 14,4)]
  | 8 => #[(some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,3), (some 16,4)]
  | 9 => #[(some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,3), (some 18,4)]
  | 10 => #[(some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,3), (some 20,4)]
  | 11 => #[(some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,2), (some 21,3), (some 22,4)]
  | 12 => #[(some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,2), (some 23,3), (some 2,4)]
  | 13 => #[(some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,3), (some 4,4)]
  | 14 => #[(some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,4), (some 18,2), (some 18,2), (some 18,3)]
  | 15 => #[(some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,4), (some 22,2), (some 22,2), (some 22,3)]
  | 16 => #[(some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,4), (some 4,2), (some 4,2), (some 4,3)]
  | 17 => #[(some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,4), (some 8,2), (some 8,2), (some 8,3)]
  | 18 => #[(some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,4), (some 12,2), (some 12,2), (some 12,3)]
  | 19 => #[(some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,4), (some 0,2), (some 0,2), (some 0,3)]
  | 20 => #[(some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,2), (some 22,3), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,4), (some 8,2)]
  | 21 => #[(some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,3), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,4), (some 0,2)]
  | 22 => #[(some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,3), (some 0,2), (some 0,2), (some 0,2), (some 0,3), (some 1,2), (some 1,2), (some 1,3)]
  | 23 => #[(some 1,1), (some 1,1), (some 1,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | _ => #[]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem owner_checked (i : Fin 24) : ownerOK row 76 103 3 i = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem receiver_checked (g : Fin 24) : receiverOK row 76 103 3 g = true := by
  fin_cases g <;> decide +kernel

theorem grid : GridSpan 24 76 103 (expected 24 76 103) :=
  grid_of_plain_decisions row (by decide) (by decide) (by decide) (by decide) 3
    owner_checked receiver_checked

#print axioms grid
end RectangularH3.SmallWide.Case24_76_103
