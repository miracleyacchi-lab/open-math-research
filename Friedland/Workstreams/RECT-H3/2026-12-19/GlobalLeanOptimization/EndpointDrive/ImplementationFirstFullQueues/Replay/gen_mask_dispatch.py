import csv,json,collections
from pathlib import Path
p=Path('/tmp/h3-third-next'); d=p/'src'
want=collections.defaultdict(list)
for a,b,e in json.loads((p/'PAD101-ALLOCATIONS.json').read_text()):want[a].append(b)
assert sum(map(len,want.values()))==383
with (d/'ThirdAllocationMaskWidthsNext.lean').open('w') as f:
 f.write('''import ThirdNegativeArithmeticModel

namespace RectangularH3.ThirdNegativeArithmetic

def allocationWidthsNext : Array (List Nat) := #[
''')
 f.write(',\n'.join('  '+str(want[a]) for a in range(116)))
 f.write(''']
def tinyWingWidthsNext (a b : Nat) : Bool :=
  [(13,27),(14,49),(15,31),(18,37)].contains (a,b)

def allocationMaskRowAgreesNext (a : Nat) : Bool :=
  (List.range (upper a+1)).all (fun b =>
    (remainingMasks[a]!).testBit b == ((allocationWidthsNext[a]!).contains b || tinyWingWidthsNext a b))

theorem allocation_width_or_tinyWing_next {a b : Nat}
    (hr : allocationMaskRowAgreesNext a=true) (hb : b≤upper a)
    (hm : (remainingMasks[a]!).testBit b=true) :
    b ∈ allocationWidthsNext[a]! ∨ tinyWingWidthsNext a b=true := by
  have he := beq_iff_eq.mp (List.all_eq_true.mp hr b (List.mem_range.mpr (by omega)))
  rw [hm] at he
  simpa only [Bool.or_eq_true, List.contains_iff_mem] using he.symm

#print axioms allocation_width_or_tinyWing_next
end RectangularH3.ThirdNegativeArithmetic
''')
for lo in range(9,116,8):
 hi=min(115,lo+7)
 (d/f'ThirdAllocationMaskRows{lo}To{hi}Next.lean').write_text(f'''import ThirdAllocationMaskWidthsNext

namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem allocationMaskRows{lo}To{hi}Next :
    (List.range' {lo} {hi-lo+1}).all allocationMaskRowAgreesNext = true := by decide +kernel
#print axioms allocationMaskRows{lo}To{hi}Next
end RectangularH3.ThirdNegativeArithmetic
''')
