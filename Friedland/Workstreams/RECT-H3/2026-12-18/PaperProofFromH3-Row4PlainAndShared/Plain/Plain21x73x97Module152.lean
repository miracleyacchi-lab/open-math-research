import PlainChecker152

/-! Pinned literal plain residual (21,73,97); typed packet data and two
row-wise finite predicates. All geometry is an import. -/
namespace RectangularH3.SmallWide.Case21_73_97
open RectangularH3.SmallWide.PlainChecker152 RectangularH3.EarlyTransport46

def row (i : Fin 21) : Array (Option (Fin 21) × ℕ) :=
  match i.val with
  | 0 => #[(some 15,1), (some 15,1), (some 19,1), (some 19,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | 1 => #[(some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,3)]
  | 2 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,4)]
  | 3 => #[(some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,3)]
  | 4 => #[(some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,4)]
  | 5 => #[(some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,3)]
  | 6 => #[(some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,4)]
  | 7 => #[(some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,3)]
  | 8 => #[(some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,4)]
  | 9 => #[(some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,3)]
  | 10 => #[(some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,2), (some 19,4)]
  | 11 => #[(some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,3)]
  | 12 => #[(some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,4), (some 16,2), (some 16,2), (some 16,2)]
  | 13 => #[(some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,4), (some 20,2), (some 20,4)]
  | 14 => #[(some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 20,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,4)]
  | 15 => #[(some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,4), (some 6,2), (some 6,4)]
  | 16 => #[(some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,2), (some 8,4), (some 10,2), (some 10,2), (some 10,2)]
  | 17 => #[(some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,4), (some 1,2), (some 1,4)]
  | 18 => #[(some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,4)]
  | 19 => #[(some 0,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,4), (some 1,2), (some 1,2), (some 1,4), (some 2,2)]
  | 20 => #[(some 1,2), (some 2,2), (some 2,2), (some 2,2), (some 3,2), (some 5,2), (some 9,2), (some 10,2), (some 13,2), (some 17,2), (some 7,2), (some 11,4)]
  | _ => #[]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem owner_checked (i : Fin 21) : ownerOK row 73 97 3 i = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem receiver_checked (g : Fin 21) : receiverOK row 73 97 3 g = true := by
  fin_cases g <;> decide +kernel

theorem grid : GridSpan 21 73 97 (expected 21 73 97) :=
  grid_of_plain_decisions row (by decide) (by decide) (by decide) (by decide) 3
    owner_checked receiver_checked

#print axioms grid
end RectangularH3.SmallWide.Case21_73_97
