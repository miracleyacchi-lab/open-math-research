from pathlib import Path
import sys,json
w=Path(sys.argv[1]); d=json.loads((w/'generated/poles.json').read_text())['reserve']; O=2**453; B=2**485
for tag in sys.argv[2:]:
 i=int(tag[3:]) if tag.startswith('Aug') else None
 data=d['radial'] if i is None else d['augmented'][i]
 name='radial' if i is None else f'aug{i}'
 module=f'PolesPacked{tag}'
 n=len(data['quotient']); rows=30 if i is None else 43
 F=name+'F'; A='reserveRadial' if i is None else name+'A'
 nums=[sum((data['quotient'][k][j]+O)*B**k for k in range(n)) for j in range(48)]
 s=f'''import PolesPackedAnnihilation
import {module}Data
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open scoped BigOperators
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
def {name}OffsetPackData : Array ℕ := #[{','.join(map(str,nums))}]
def {name}OffsetPack (j : Fin 48) : ℕ := {name}OffsetPackData.getD j.val 0
def {name}Left (i : Fin {rows}) (j : Fin 48) : ℕ := ({A} i j).toNat
def {name}Right (j : Fin 48) (k : Fin {n}) : ℕ := ({F} k j + (2^453 : ℤ)).toNat

set_option maxRecDepth 20000
set_option exponentiation.threshold 512
set_option maxHeartbeats 20000000
theorem {name}LeftBounds (i : Fin {rows}) :
    ∀ j : Fin 48, 0 ≤ {A} i j ∧ {name}Left i j ≤ 2^20 := by
  fin_cases i <;> decide +kernel
theorem {name}RightBounds (i : Fin {n}) :
    ∀ j : Fin 48, 0 ≤ {F} i j + (2^453 : ℤ) ∧ {name}Right j i ≤ 2^454 := by
  fin_cases i <;> decide +kernel
theorem {name}OffsetReadback (j : Fin 48) :
    pack (2^485) (List.ofFn ({name}Right j)) = {name}OffsetPack j := by
  fin_cases j <;> decide +kernel
theorem {name}DotPack (i : Fin {rows}) :
    (∑ j : Fin 48, {name}Left i j * {name}OffsetPack j) =
    pack (2^485) (List.ofFn (fun _ : Fin {n} => 2^453 * ∑ j : Fin 48, {name}Left i j)) := by
  fin_cases i <;> decide +kernel

theorem {name}Annihilate : {A} * {F}.transpose = 0 := by
  apply integer_annihilation_of_offset_pack {A} {F} {name}Left {name}Right
    (2^453) (2^485) (by decide) ?_ ?_ {name}OffsetPack {name}OffsetReadback ?_ ?_ {name}DotPack
  · intro i j
    exact Int.toNat_of_nonneg ({name}LeftBounds i j).1
  · intro j k
    exact Int.toNat_of_nonneg ({name}RightBounds k j).1
  · intro i k
    calc
      _ ≤ ∑ _ : Fin 48, 2^20 * 2^454 := by
        exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul ({name}LeftBounds i j).2 ({name}RightBounds k j).2)
      _ = 48*(2^20 * 2^454) := by simp
      _ < _ := by decide +kernel
  · intro i
    have h : (∑ j : Fin 48, {name}Left i j) ≤ 48*2^20 := by
      calc
         _ ≤ ∑ _ : Fin 48, 2^20 := Finset.sum_le_sum (fun j _ => ({name}LeftBounds i j).2)
         _ = _ := by simp
    exact (Nat.mul_le_mul_left (2^453) h).trans_lt (by decide +kernel)
#print axioms {name}Annihilate
end RectH3.Generated.Poles_Reserve
'''
 (w/'src'/(module+'Offset.lean')).write_text(s)
