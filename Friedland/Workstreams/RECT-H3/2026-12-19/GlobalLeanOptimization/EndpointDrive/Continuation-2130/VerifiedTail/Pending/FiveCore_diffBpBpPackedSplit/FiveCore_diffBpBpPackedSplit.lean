import FiveCore_diffBpBpPackedChunk00
import FiveCore_diffBpBpPackedChunk04
import FiveCore_diffBpBpPackedChunk08
import FiveCore_diffBpBpPackedChunk12
import FiveCore_diffBpBpPackedChunk16
import FiveCore_diffBpBpPackedChunk20
import FiveCore_diffBpBpPackedChunk24
import FiveCore_diffBpBpPackedChunk28
import FiveCore_diffBpBpPackedChunk32
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
theorem sourcePackedReadback (i : Fin 35) : pack radix (List.ofFn (fun j => (exactMinor i j).val)) = sourcePacked i := by
  by_cases hn0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0,by omega⟩
    have he : row00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using readback00 j
  by_cases hn4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4,by omega⟩
    have he : row04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using readback04 j
  by_cases hn8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8,by omega⟩
    have he : row08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using readback08 j
  by_cases hn12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12,by omega⟩
    have he : row12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using readback12 j
  by_cases hn16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16,by omega⟩
    have he : row16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using readback16 j
  by_cases hn20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20,by omega⟩
    have he : row20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using readback20 j
  by_cases hn24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24,by omega⟩
    have he : row24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using readback24 j
  by_cases hn28 : i.val < 32
  · let j : Fin 4 := ⟨i.val-28,by omega⟩
    have he : row28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
    simpa only [he] using readback28 j
  let j : Fin 3 := ⟨i.val-32,by omega⟩
  have he : row32 j = i := by apply Fin.ext; change 32+(i.val-32)=i.val; omega
  simpa only [he] using readback32 j
theorem packedCarryBound (i : Fin 35) : ∀ j, (if i=j then 1 else 0) + 1009 * carry i j < radix := by
  by_cases hn0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0,by omega⟩
    have he : row00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using bound00 j
  by_cases hn4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4,by omega⟩
    have he : row04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using bound04 j
  by_cases hn8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8,by omega⟩
    have he : row08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using bound08 j
  by_cases hn12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12,by omega⟩
    have he : row12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using bound12 j
  by_cases hn16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16,by omega⟩
    have he : row16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using bound16 j
  by_cases hn20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20,by omega⟩
    have he : row20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using bound20 j
  by_cases hn24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24,by omega⟩
    have he : row24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using bound24 j
  by_cases hn28 : i.val < 32
  · let j : Fin 4 := ⟨i.val-28,by omega⟩
    have he : row28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
    simpa only [he] using bound28 j
  let j : Fin 3 := ⟨i.val-32,by omega⟩
  have he : row32 j = i := by apply Fin.ext; change 32+(i.val-32)=i.val; omega
  simpa only [he] using bound32 j
theorem packedDot (i : Fin 35) : (∑ k : Fin 35, (cotangentInv i k).val * sourcePacked k) = radix^i.val + 1009 * pack radix (List.ofFn (carry i)) := by
  by_cases hn0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0,by omega⟩
    have he : row00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using dot00 j
  by_cases hn4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4,by omega⟩
    have he : row04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using dot04 j
  by_cases hn8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8,by omega⟩
    have he : row08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using dot08 j
  by_cases hn12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12,by omega⟩
    have he : row12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using dot12 j
  by_cases hn16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16,by omega⟩
    have he : row16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using dot16 j
  by_cases hn20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20,by omega⟩
    have he : row20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using dot20 j
  by_cases hn24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24,by omega⟩
    have he : row24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using dot24 j
  by_cases hn28 : i.val < 32
  · let j : Fin 4 := ⟨i.val-28,by omega⟩
    have he : row28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
    simpa only [he] using dot28 j
  let j : Fin 3 := ⟨i.val-32,by omega⟩
  have he : row32 j = i := by apply Fin.ext; change 32+(i.val-32)=i.val; omega
  simpa only [he] using dot32 j
theorem actualCotangentCheck : cotangentInv * exactMinor = 1 :=
  exact_inverse_of_packed_rows (by decide) exactMinor cotangentInv sourcePacked carry
    sourcePackedReadback packedCarryBound packedDot

theorem cotangentCharZero :
    Function.Injective (cotangentInt.map (Int.castRingHom ℂ)).mulVec :=
  injective_int_cotangent_of_mod_rows cotangentInt cotangentRows cotangentInv actualCotangentCheck

#print axioms actualCotangentCheck
#print axioms cotangentCharZero

end RectH3.Generated.FiveCore_diffBpBp
