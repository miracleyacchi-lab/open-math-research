import PolesPackedAug0RankChunk00
import PolesPackedAug0RankChunk04
import PolesPackedAug0RankChunk08
import PolesPackedAug0RankChunk12
import PolesPackedAug0RankChunk16
import PolesPackedAug0RankChunk20
import PolesPackedAug0RankChunk24
import PolesPackedAug0RankChunk28
import PolesPackedAug0RankChunk32
import PolesPackedAug0RankChunk36
import PolesPackedAug0RankChunk40
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open Matrix RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
theorem aug0Checked0 (i : Fin 42) : pack radix (List.ofFn (fun j => (aug0ExactMinor i j).val)) = aug0Pack i := by
  by_cases h0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0, by omega⟩
    have he : aug0Row00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using aug0Check0_00 j
  by_cases h4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4, by omega⟩
    have he : aug0Row04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using aug0Check0_04 j
  by_cases h8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8, by omega⟩
    have he : aug0Row08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using aug0Check0_08 j
  by_cases h12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12, by omega⟩
    have he : aug0Row12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using aug0Check0_12 j
  by_cases h16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16, by omega⟩
    have he : aug0Row16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using aug0Check0_16 j
  by_cases h20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20, by omega⟩
    have he : aug0Row20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using aug0Check0_20 j
  by_cases h24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24, by omega⟩
    have he : aug0Row24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using aug0Check0_24 j
  by_cases h28 : i.val < 32
  · let j : Fin 4 := ⟨i.val-28, by omega⟩
    have he : aug0Row28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
    simpa only [he] using aug0Check0_28 j
  by_cases h32 : i.val < 36
  · let j : Fin 4 := ⟨i.val-32, by omega⟩
    have he : aug0Row32 j = i := by apply Fin.ext; change 32+(i.val-32)=i.val; omega
    simpa only [he] using aug0Check0_32 j
  by_cases h36 : i.val < 40
  · let j : Fin 4 := ⟨i.val-36, by omega⟩
    have he : aug0Row36 j = i := by apply Fin.ext; change 36+(i.val-36)=i.val; omega
    simpa only [he] using aug0Check0_36 j
  let j : Fin 2 := ⟨i.val-40, by omega⟩
  have he : aug0Row40 j = i := by apply Fin.ext; change 40+(i.val-40)=i.val; omega
  simpa only [he] using aug0Check0_40 j
theorem aug0Checked1 (i : Fin 42) : ∀ j : Fin 42, (if i=j then 1 else 0) + 1009 * aug0Carry i j < radix := by
  by_cases h0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0, by omega⟩
    have he : aug0Row00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using aug0Check1_00 j
  by_cases h4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4, by omega⟩
    have he : aug0Row04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using aug0Check1_04 j
  by_cases h8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8, by omega⟩
    have he : aug0Row08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using aug0Check1_08 j
  by_cases h12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12, by omega⟩
    have he : aug0Row12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using aug0Check1_12 j
  by_cases h16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16, by omega⟩
    have he : aug0Row16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using aug0Check1_16 j
  by_cases h20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20, by omega⟩
    have he : aug0Row20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using aug0Check1_20 j
  by_cases h24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24, by omega⟩
    have he : aug0Row24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using aug0Check1_24 j
  by_cases h28 : i.val < 32
  · let j : Fin 4 := ⟨i.val-28, by omega⟩
    have he : aug0Row28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
    simpa only [he] using aug0Check1_28 j
  by_cases h32 : i.val < 36
  · let j : Fin 4 := ⟨i.val-32, by omega⟩
    have he : aug0Row32 j = i := by apply Fin.ext; change 32+(i.val-32)=i.val; omega
    simpa only [he] using aug0Check1_32 j
  by_cases h36 : i.val < 40
  · let j : Fin 4 := ⟨i.val-36, by omega⟩
    have he : aug0Row36 j = i := by apply Fin.ext; change 36+(i.val-36)=i.val; omega
    simpa only [he] using aug0Check1_36 j
  let j : Fin 2 := ⟨i.val-40, by omega⟩
  have he : aug0Row40 j = i := by apply Fin.ext; change 40+(i.val-40)=i.val; omega
  simpa only [he] using aug0Check1_40 j
theorem aug0Checked2 (i : Fin 42) : (∑ k : Fin 42, (aug0RankInv i k).val * aug0Pack k) = radix^(i).val + 1009 * pack radix (List.ofFn (aug0Carry i)) := by
  by_cases h0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0, by omega⟩
    have he : aug0Row00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using aug0Check2_00 j
  by_cases h4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4, by omega⟩
    have he : aug0Row04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using aug0Check2_04 j
  by_cases h8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8, by omega⟩
    have he : aug0Row08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using aug0Check2_08 j
  by_cases h12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12, by omega⟩
    have he : aug0Row12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using aug0Check2_12 j
  by_cases h16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16, by omega⟩
    have he : aug0Row16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using aug0Check2_16 j
  by_cases h20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20, by omega⟩
    have he : aug0Row20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using aug0Check2_20 j
  by_cases h24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24, by omega⟩
    have he : aug0Row24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using aug0Check2_24 j
  by_cases h28 : i.val < 32
  · let j : Fin 4 := ⟨i.val-28, by omega⟩
    have he : aug0Row28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
    simpa only [he] using aug0Check2_28 j
  by_cases h32 : i.val < 36
  · let j : Fin 4 := ⟨i.val-32, by omega⟩
    have he : aug0Row32 j = i := by apply Fin.ext; change 32+(i.val-32)=i.val; omega
    simpa only [he] using aug0Check2_32 j
  by_cases h36 : i.val < 40
  · let j : Fin 4 := ⟨i.val-36, by omega⟩
    have he : aug0Row36 j = i := by apply Fin.ext; change 36+(i.val-36)=i.val; omega
    simpa only [he] using aug0Check2_36 j
  let j : Fin 2 := ⟨i.val-40, by omega⟩
  have he : aug0Row40 j = i := by apply Fin.ext; change 40+(i.val-40)=i.val; omega
  simpa only [he] using aug0Check2_40 j
theorem aug0RankCheck : aug0RankInv * aug0ExactMinor = 1 := by
  exact exact_inverse_of_packed_rows (by decide) aug0ExactMinor aug0RankInv aug0Pack aug0Carry aug0Checked0 aug0Checked1 aug0Checked2
#print axioms aug0RankCheck
end RectH3.Generated.Poles_Reserve
