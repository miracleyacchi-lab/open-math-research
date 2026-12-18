import PlainChecker152

/-! Pinned literal plain residual (21,71,95); typed packet data and two
row-wise finite predicates. All geometry is an import. -/
namespace RectangularH3.SmallWide.Case21_71_95
open RectangularH3.SmallWide.PlainChecker152 RectangularH3.EarlyTransport46

def row (i : Fin 21) : Array (Option (Fin 21) × ℕ) :=
  match i.val with
  | 0 => #[(some 6,1), (some 8,1), (some 10,1), (some 12,1), (some 14,1), (some 16,1), (some 18,1), (some 20,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | 1 => #[(some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2)]
  | 2 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,3)]
  | 3 => #[(some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2)]
  | 4 => #[(some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,3)]
  | 5 => #[(some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2)]
  | 6 => #[(some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,3)]
  | 7 => #[(some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2)]
  | 8 => #[(some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,3)]
  | 9 => #[(some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2)]
  | 10 => #[(some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,3)]
  | 11 => #[(some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2)]
  | 12 => #[(some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 16,2), (some 16,2), (some 16,3)]
  | 13 => #[(some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 20,2), (some 20,2), (some 20,2)]
  | 14 => #[(some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 4,2), (some 4,2), (some 4,3)]
  | 15 => #[(some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 8,2), (some 8,2), (some 8,2)]
  | 16 => #[(some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 12,2), (some 12,2), (some 12,3)]
  | 17 => #[(some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2)]
  | 18 => #[(some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,3), (some 12,2)]
  | 19 => #[(some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,4), (some 12,2), (some 12,2), (some 12,2), (some 12,4), (some 0,4)]
  | 20 => #[(some 3,2), (some 5,2), (some 9,2), (some 13,2), (some 17,2), (some 4,2), (some 7,2), (some 11,2), (some 15,2), (some 19,2), (some 1,2), (some 2,3)]
  | _ => #[]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem owner_checked (i : Fin 21) : ownerOK row 71 95 3 i = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem receiver_checked (g : Fin 21) : receiverOK row 71 95 3 g = true := by
  fin_cases g <;> decide +kernel

theorem grid : GridSpan 21 71 95 (expected 21 71 95) :=
  grid_of_plain_decisions row (by decide) (by decide) (by decide) (by decide) 3
    owner_checked receiver_checked

#print axioms grid
end RectangularH3.SmallWide.Case21_71_95
