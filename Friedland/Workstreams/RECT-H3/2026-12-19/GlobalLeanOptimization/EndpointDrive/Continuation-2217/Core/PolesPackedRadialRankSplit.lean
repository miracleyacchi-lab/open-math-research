import PolesPackedRadialRankChunk00
import PolesPackedRadialRankChunk04
import PolesPackedRadialRankChunk08
import PolesPackedRadialRankChunk12
import PolesPackedRadialRankChunk16
import PolesPackedRadialRankChunk20
import PolesPackedRadialRankChunk24
import PolesPackedRadialRankChunk28
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open Matrix RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
theorem radialChecked0 (i : Fin 30) : pack radix (List.ofFn (fun j => (radialExactMinor i j).val)) = radialPack i := by
  by_cases h0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0, by omega⟩
    have he : radialRow00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using radialCheck0_00 j
  by_cases h4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4, by omega⟩
    have he : radialRow04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using radialCheck0_04 j
  by_cases h8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8, by omega⟩
    have he : radialRow08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using radialCheck0_08 j
  by_cases h12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12, by omega⟩
    have he : radialRow12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using radialCheck0_12 j
  by_cases h16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16, by omega⟩
    have he : radialRow16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using radialCheck0_16 j
  by_cases h20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20, by omega⟩
    have he : radialRow20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using radialCheck0_20 j
  by_cases h24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24, by omega⟩
    have he : radialRow24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using radialCheck0_24 j
  let j : Fin 2 := ⟨i.val-28, by omega⟩
  have he : radialRow28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
  simpa only [he] using radialCheck0_28 j
theorem radialChecked1 (i : Fin 30) : ∀ j : Fin 30, (if i=j then 1 else 0) + 1009 * radialCarry i j < radix := by
  by_cases h0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0, by omega⟩
    have he : radialRow00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using radialCheck1_00 j
  by_cases h4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4, by omega⟩
    have he : radialRow04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using radialCheck1_04 j
  by_cases h8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8, by omega⟩
    have he : radialRow08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using radialCheck1_08 j
  by_cases h12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12, by omega⟩
    have he : radialRow12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using radialCheck1_12 j
  by_cases h16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16, by omega⟩
    have he : radialRow16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using radialCheck1_16 j
  by_cases h20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20, by omega⟩
    have he : radialRow20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using radialCheck1_20 j
  by_cases h24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24, by omega⟩
    have he : radialRow24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using radialCheck1_24 j
  let j : Fin 2 := ⟨i.val-28, by omega⟩
  have he : radialRow28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
  simpa only [he] using radialCheck1_28 j
theorem radialChecked2 (i : Fin 30) : (∑ k : Fin 30, (radialRankInv i k).val * radialPack k) = radix^(i).val + 1009 * pack radix (List.ofFn (radialCarry i)) := by
  by_cases h0 : i.val < 4
  · let j : Fin 4 := ⟨i.val-0, by omega⟩
    have he : radialRow00 j = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using radialCheck2_00 j
  by_cases h4 : i.val < 8
  · let j : Fin 4 := ⟨i.val-4, by omega⟩
    have he : radialRow04 j = i := by apply Fin.ext; change 4+(i.val-4)=i.val; omega
    simpa only [he] using radialCheck2_04 j
  by_cases h8 : i.val < 12
  · let j : Fin 4 := ⟨i.val-8, by omega⟩
    have he : radialRow08 j = i := by apply Fin.ext; change 8+(i.val-8)=i.val; omega
    simpa only [he] using radialCheck2_08 j
  by_cases h12 : i.val < 16
  · let j : Fin 4 := ⟨i.val-12, by omega⟩
    have he : radialRow12 j = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using radialCheck2_12 j
  by_cases h16 : i.val < 20
  · let j : Fin 4 := ⟨i.val-16, by omega⟩
    have he : radialRow16 j = i := by apply Fin.ext; change 16+(i.val-16)=i.val; omega
    simpa only [he] using radialCheck2_16 j
  by_cases h20 : i.val < 24
  · let j : Fin 4 := ⟨i.val-20, by omega⟩
    have he : radialRow20 j = i := by apply Fin.ext; change 20+(i.val-20)=i.val; omega
    simpa only [he] using radialCheck2_20 j
  by_cases h24 : i.val < 28
  · let j : Fin 4 := ⟨i.val-24, by omega⟩
    have he : radialRow24 j = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using radialCheck2_24 j
  let j : Fin 2 := ⟨i.val-28, by omega⟩
  have he : radialRow28 j = i := by apply Fin.ext; change 28+(i.val-28)=i.val; omega
  simpa only [he] using radialCheck2_28 j
theorem radialRankCheck : radialRankInv * radialExactMinor = 1 := by
  exact exact_inverse_of_packed_rows (by decide) radialExactMinor radialRankInv radialPack radialCarry radialChecked0 radialChecked1 radialChecked2
#print axioms radialRankCheck
end RectH3.Generated.Poles_Reserve
