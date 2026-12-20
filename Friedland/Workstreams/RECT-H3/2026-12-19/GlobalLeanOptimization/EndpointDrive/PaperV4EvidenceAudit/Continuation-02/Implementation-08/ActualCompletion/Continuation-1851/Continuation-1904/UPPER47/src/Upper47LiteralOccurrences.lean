import Upper47LiteralKeys

namespace RectangularH3.External.Upper47

/-- An original record, indexed in the published MARKED log order. -/
structure OriginalRecord where
  a : Nat
  b : Nat
  E : Nat
  top : Nat
  cut : Nat
  H : Nat
  q : Nat
  v : Nat

def originalRecords : List OriginalRecord := [
  ⟨25, 25, 76, 346, 5, 14, 1, 1⟩,
  ⟨25, 25, 77, 341, 5, 14, 1, 2⟩,
  ⟨25, 25, 78, 336, 5, 14, 1, 3⟩,
  ⟨25, 25, 79, 331, 5, 14, 1, 4⟩,
  ⟨25, 25, 157, 143, 6, 26, 1, 0⟩,
  ⟨25, 25, 160, 139, 6, 26, 4, 0⟩,
  ⟨25, 25, 161, 138, 6, 26, 5, 0⟩,
  ⟨25, 25, 162, 137, 6, 26, 6, 0⟩,
  ⟨25, 25, 163, 136, 6, 27, 1, 0⟩,
  ⟨25, 25, 164, 134, 6, 27, 2, 0⟩,
  ⟨25, 25, 173, 125, 6, 28, 5, 0⟩,
  ⟨25, 25, 179, 119, 6, 29, 5, 0⟩,
  ⟨25, 26, 79, 354, 5, 14, 1, 3⟩,
  ⟨25, 26, 80, 349, 5, 14, 1, 4⟩,
  ⟨25, 26, 81, 344, 5, 15, 1, 0⟩,
  ⟨25, 26, 83, 334, 5, 15, 1, 2⟩,
  ⟨25, 26, 174, 134, 6, 28, 3, 0⟩,
  ⟨25, 26, 182, 126, 6, 29, 4, 0⟩,
  ⟨25, 26, 183, 125, 6, 29, 4, 1⟩,
  ⟨25, 27, 82, 361, 5, 15, 1, 0⟩,
  ⟨25, 27, 186, 131, 6, 30, 2, 0⟩,
  ⟨25, 27, 187, 130, 6, 30, 2, 1⟩,
  ⟨25, 28, 183, 144, 6, 29, 2, 1⟩,
  ⟨25, 28, 184, 143, 6, 29, 2, 2⟩,
  ⟨25, 29, 190, 146, 6, 30, 2, 0⟩,
  ⟨25, 29, 191, 145, 6, 30, 2, 1⟩,
  ⟨25, 29, 192, 144, 6, 30, 2, 2⟩,
  ⟨25, 29, 194, 142, 6, 30, 2, 4⟩,
  ⟨25, 29, 195, 141, 6, 30, 3, 0⟩,
  ⟨26, 26, 79, 377, 5, 14, 1, 3⟩,
  ⟨26, 26, 80, 372, 5, 14, 1, 4⟩,
  ⟨26, 26, 81, 367, 5, 15, 1, 0⟩,
  ⟨26, 26, 82, 362, 5, 15, 1, 1⟩,
  ⟨26, 26, 172, 146, 6, 28, 2, 0⟩,
  ⟨26, 27, 82, 385, 5, 15, 1, 0⟩,
  ⟨26, 27, 83, 380, 5, 15, 1, 1⟩,
  ⟨26, 27, 84, 375, 5, 15, 1, 2⟩,
  ⟨26, 28, 85, 393, 5, 15, 1, 2⟩,
  ⟨27, 27, 82, 410, 5, 15, 1, 0⟩,
  ⟨27, 27, 83, 404, 5, 15, 1, 1⟩,
  ⟨27, 27, 84, 399, 5, 15, 1, 2⟩,
  ⟨27, 27, 85, 393, 5, 15, 1, 3⟩,
  ⟨27, 28, 85, 418, 5, 15, 1, 2⟩,
  ⟨27, 28, 86, 412, 5, 15, 1, 3⟩,
  ⟨27, 28, 87, 407, 5, 15, 1, 4⟩,
  ⟨29, 30, 93, 476, 5, 16, 1, 3⟩,
  ⟨29, 31, 94, 496, 5, 16, 1, 3⟩
]

structure OriginalGroup where
  width : Nat
  corank : Nat
  mark : Nat

/-- These are physical group labels in their original canonical order, not just
the three types. Distinct labels of the same type do not count as self. -/
def OriginalRecord.groups (R : OriginalRecord) : List OriginalGroup :=
  List.replicate R.cut ⟨4,R.H,1⟩ ++
  List.replicate (R.b - 4*R.cut - R.v) ⟨1,R.q,0⟩ ++
  List.replicate R.v ⟨1,R.q+1,0⟩

def LiteralKey.signature (K : LiteralKey) : List Nat :=
  [K.a,K.cut,K.sourceW,K.sourceH,K.sourceMark,K.targetW,K.targetH,K.targetMark,K.self]

structure KeyOccurrence where
  record : Nat
  source : Nat
  target : Nat

def KeyOccurrence.signature (w : KeyOccurrence) : Option (List Nat) := do
  let R ← originalRecords[w.record]?
  let g ← R.groups[w.source]?
  let h ← R.groups[w.target]?
  return [R.a,R.cut,g.width,g.corank,g.mark,h.width,h.corank,h.mark,
    if w.source = w.target then 1 else 0]

def checkedOccurrences (keys : List LiteralKey) (occurrences : List KeyOccurrence) : Bool :=
  occurrences.map KeyOccurrence.signature == keys.map (fun K => some K.signature)

set_option maxRecDepth 12000

def literalOccurrences0 : List KeyOccurrence := [
  ⟨0, 5, 6⟩,
  ⟨0, 5, 5⟩,
  ⟨0, 5, 9⟩,
  ⟨0, 5, 0⟩,
  ⟨14, 5, 0⟩,
  ⟨0, 9, 5⟩,
  ⟨1, 8, 9⟩,
  ⟨0, 9, 9⟩,
  ⟨0, 9, 0⟩,
  ⟨15, 9, 0⟩,
  ⟨0, 0, 5⟩,
  ⟨0, 0, 9⟩,
  ⟨0, 0, 1⟩,
  ⟨0, 0, 0⟩,
  ⟨14, 0, 5⟩,
  ⟨15, 0, 9⟩,
  ⟨14, 0, 1⟩,
  ⟨14, 0, 0⟩,
  ⟨4, 6, 6⟩,
  ⟨4, 6, 0⟩,
  ⟨8, 6, 0⟩,
  ⟨20, 6, 7⟩,
  ⟨9, 6, 6⟩,
  ⟨21, 6, 8⟩,
  ⟨9, 6, 0⟩,
  ⟨22, 6, 0⟩,
  ⟨20, 6, 0⟩,
  ⟨21, 8, 6⟩,
  ⟨16, 6, 7⟩,
  ⟨16, 6, 6⟩
]

theorem literalOccurrences0_checked : checkedOccurrences literalKeyBatch0 literalOccurrences0 = true := by decide +kernel

def literalOccurrences1 : List KeyOccurrence := [
  ⟨16, 6, 0⟩,
  ⟨22, 9, 0⟩,
  ⟨21, 8, 0⟩,
  ⟨17, 6, 7⟩,
  ⟨5, 6, 6⟩,
  ⟨18, 6, 7⟩,
  ⟨5, 6, 0⟩,
  ⟨17, 6, 0⟩,
  ⟨18, 7, 6⟩,
  ⟨6, 6, 6⟩,
  ⟨6, 6, 0⟩,
  ⟨10, 6, 0⟩,
  ⟨11, 6, 0⟩,
  ⟨7, 6, 6⟩,
  ⟨7, 6, 0⟩,
  ⟨4, 0, 6⟩,
  ⟨5, 0, 6⟩,
  ⟨6, 0, 6⟩,
  ⟨7, 0, 6⟩,
  ⟨4, 0, 1⟩,
  ⟨4, 0, 0⟩,
  ⟨8, 0, 6⟩,
  ⟨9, 0, 6⟩,
  ⟨8, 0, 1⟩,
  ⟨8, 0, 0⟩,
  ⟨16, 0, 6⟩,
  ⟨10, 0, 6⟩,
  ⟨10, 0, 1⟩,
  ⟨10, 0, 0⟩,
  ⟨22, 0, 6⟩
]

theorem literalOccurrences1_checked : checkedOccurrences literalKeyBatch1 literalOccurrences1 = true := by decide +kernel

def literalOccurrences2 : List KeyOccurrence := [
  ⟨22, 0, 9⟩,
  ⟨17, 0, 6⟩,
  ⟨11, 0, 6⟩,
  ⟨11, 0, 1⟩,
  ⟨11, 0, 0⟩,
  ⟨20, 0, 6⟩,
  ⟨21, 0, 8⟩,
  ⟨20, 0, 1⟩,
  ⟨20, 0, 0⟩,
  ⟨29, 5, 6⟩,
  ⟨29, 5, 5⟩,
  ⟨29, 5, 8⟩,
  ⟨29, 5, 0⟩,
  ⟨31, 5, 0⟩,
  ⟨29, 8, 5⟩,
  ⟨29, 8, 9⟩,
  ⟨29, 8, 8⟩,
  ⟨29, 8, 0⟩,
  ⟨32, 10, 0⟩,
  ⟨29, 0, 5⟩,
  ⟨29, 0, 8⟩,
  ⟨29, 0, 1⟩,
  ⟨29, 0, 0⟩,
  ⟨31, 0, 5⟩,
  ⟨32, 0, 10⟩,
  ⟨31, 0, 1⟩,
  ⟨31, 0, 0⟩,
  ⟨33, 6, 7⟩,
  ⟨33, 6, 6⟩,
  ⟨33, 6, 0⟩
]

theorem literalOccurrences2_checked : checkedOccurrences literalKeyBatch2 literalOccurrences2 = true := by decide +kernel

def literalOccurrences3 : List KeyOccurrence := [
  ⟨33, 0, 6⟩,
  ⟨33, 0, 1⟩,
  ⟨33, 0, 0⟩,
  ⟨38, 5, 6⟩,
  ⟨38, 5, 5⟩,
  ⟨39, 5, 11⟩,
  ⟨38, 5, 0⟩,
  ⟨39, 11, 5⟩,
  ⟨40, 10, 11⟩,
  ⟨39, 11, 11⟩,
  ⟨39, 11, 0⟩,
  ⟨38, 0, 5⟩,
  ⟨39, 0, 11⟩,
  ⟨38, 0, 1⟩,
  ⟨38, 0, 0⟩,
  ⟨45, 5, 6⟩,
  ⟨45, 5, 5⟩,
  ⟨45, 5, 12⟩,
  ⟨45, 5, 0⟩,
  ⟨45, 12, 5⟩,
  ⟨45, 12, 13⟩,
  ⟨45, 12, 12⟩,
  ⟨45, 12, 0⟩,
  ⟨45, 0, 5⟩,
  ⟨45, 0, 12⟩,
  ⟨45, 0, 1⟩,
  ⟨45, 0, 0⟩
]

theorem literalOccurrences3_checked : checkedOccurrences literalKeyBatch3 literalOccurrences3 = true := by decide +kernel


def literalOccurrences117 : List KeyOccurrence :=
  literalOccurrences0 ++ literalOccurrences1 ++ literalOccurrences2 ++ literalOccurrences3

theorem checkedOccurrences_eq {ks : List LiteralKey} {ws : List KeyOccurrence}
    (h : checkedOccurrences ks ws = true) :
    ws.map KeyOccurrence.signature = ks.map (fun K => some K.signature) :=
  eq_of_beq h

theorem literal117_occurrences :
    literalOccurrences117.map KeyOccurrence.signature =
      literal117.map (fun K => some K.signature) := by
  simp only [literalOccurrences117, literal117, List.map_append]
  rw [checkedOccurrences_eq literalOccurrences0_checked,
    checkedOccurrences_eq literalOccurrences1_checked,
    checkedOccurrences_eq literalOccurrences2_checked,
    checkedOccurrences_eq literalOccurrences3_checked]

#print axioms literal117_occurrences
end RectangularH3.External.Upper47
