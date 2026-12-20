import PolesPackedRadialOffsetChunk0_00
import PolesPackedRadialOffsetChunk0_06
import PolesPackedRadialOffsetChunk0_12
import PolesPackedRadialOffsetChunk0_18
import PolesPackedRadialOffsetChunk0_24
import PolesPackedRadialOffsetChunk1_00
import PolesPackedRadialOffsetChunk1_06
import PolesPackedRadialOffsetChunk1_12
import PolesPackedRadialOffsetChunk2_00
import PolesPackedRadialOffsetChunk2_06
import PolesPackedRadialOffsetChunk2_12
import PolesPackedRadialOffsetChunk2_18
import PolesPackedRadialOffsetChunk2_24
import PolesPackedRadialOffsetChunk2_30
import PolesPackedRadialOffsetChunk2_36
import PolesPackedRadialOffsetChunk2_42
import PolesPackedRadialOffsetChunk3_00
import PolesPackedRadialOffsetChunk3_06
import PolesPackedRadialOffsetChunk3_12
import PolesPackedRadialOffsetChunk3_18
import PolesPackedRadialOffsetChunk3_24
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open scoped BigOperators
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 512
theorem radialLeftBounds (i : Fin 30) : ∀ j : Fin 48, 0 ≤ reserveRadial i j ∧ radialLeft i j ≤ 2^20 := by
  by_cases h0 : i.val < 6
  · let u : Fin 6 := ⟨i.val-0,by omega⟩
    have he : radialLeftBoundsAt00Index u = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using radialLeftBoundsAt00 u
  by_cases h6 : i.val < 12
  · let u : Fin 6 := ⟨i.val-6,by omega⟩
    have he : radialLeftBoundsAt06Index u = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    simpa only [he] using radialLeftBoundsAt06 u
  by_cases h12 : i.val < 18
  · let u : Fin 6 := ⟨i.val-12,by omega⟩
    have he : radialLeftBoundsAt12Index u = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using radialLeftBoundsAt12 u
  by_cases h18 : i.val < 24
  · let u : Fin 6 := ⟨i.val-18,by omega⟩
    have he : radialLeftBoundsAt18Index u = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    simpa only [he] using radialLeftBoundsAt18 u
  let u : Fin 6 := ⟨i.val-24,by omega⟩
  have he : radialLeftBoundsAt24Index u = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
  simpa only [he] using radialLeftBoundsAt24 u

theorem radialRightBounds (i : Fin 18) : ∀ j : Fin 48, 0 ≤ radialF i j + (2^453 : ℤ) ∧ radialRight j i ≤ 2^454 := by
  by_cases h0 : i.val < 6
  · let u : Fin 6 := ⟨i.val-0,by omega⟩
    have he : radialRightBoundsAt00Index u = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using radialRightBoundsAt00 u
  by_cases h6 : i.val < 12
  · let u : Fin 6 := ⟨i.val-6,by omega⟩
    have he : radialRightBoundsAt06Index u = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    simpa only [he] using radialRightBoundsAt06 u
  let u : Fin 6 := ⟨i.val-12,by omega⟩
  have he : radialRightBoundsAt12Index u = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
  simpa only [he] using radialRightBoundsAt12 u

theorem radialOffsetReadback (j : Fin 48) : pack (2^485) (List.ofFn (radialRight j)) = radialOffsetPack j := by
  by_cases h0 : j.val < 6
  · let u : Fin 6 := ⟨j.val-0,by omega⟩
    have he : radialOffsetReadbackAt00Index u = j := by apply Fin.ext; change 0+(j.val-0)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt00 u
  by_cases h6 : j.val < 12
  · let u : Fin 6 := ⟨j.val-6,by omega⟩
    have he : radialOffsetReadbackAt06Index u = j := by apply Fin.ext; change 6+(j.val-6)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt06 u
  by_cases h12 : j.val < 18
  · let u : Fin 6 := ⟨j.val-12,by omega⟩
    have he : radialOffsetReadbackAt12Index u = j := by apply Fin.ext; change 12+(j.val-12)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt12 u
  by_cases h18 : j.val < 24
  · let u : Fin 6 := ⟨j.val-18,by omega⟩
    have he : radialOffsetReadbackAt18Index u = j := by apply Fin.ext; change 18+(j.val-18)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt18 u
  by_cases h24 : j.val < 30
  · let u : Fin 6 := ⟨j.val-24,by omega⟩
    have he : radialOffsetReadbackAt24Index u = j := by apply Fin.ext; change 24+(j.val-24)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt24 u
  by_cases h30 : j.val < 36
  · let u : Fin 6 := ⟨j.val-30,by omega⟩
    have he : radialOffsetReadbackAt30Index u = j := by apply Fin.ext; change 30+(j.val-30)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt30 u
  by_cases h36 : j.val < 42
  · let u : Fin 6 := ⟨j.val-36,by omega⟩
    have he : radialOffsetReadbackAt36Index u = j := by apply Fin.ext; change 36+(j.val-36)=j.val; omega
    simpa only [he] using radialOffsetReadbackAt36 u
  let u : Fin 6 := ⟨j.val-42,by omega⟩
  have he : radialOffsetReadbackAt42Index u = j := by apply Fin.ext; change 42+(j.val-42)=j.val; omega
  simpa only [he] using radialOffsetReadbackAt42 u

theorem radialDotPack (i : Fin 30) : (∑ j : Fin 48, radialLeft i j * radialOffsetPack j) =
    pack (2^485) (List.ofFn (fun _ : Fin 18 => 2^453 * ∑ j : Fin 48, radialLeft i j)) := by
  by_cases h0 : i.val < 6
  · let u : Fin 6 := ⟨i.val-0,by omega⟩
    have he : radialDotPackAt00Index u = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using radialDotPackAt00 u
  by_cases h6 : i.val < 12
  · let u : Fin 6 := ⟨i.val-6,by omega⟩
    have he : radialDotPackAt06Index u = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    simpa only [he] using radialDotPackAt06 u
  by_cases h12 : i.val < 18
  · let u : Fin 6 := ⟨i.val-12,by omega⟩
    have he : radialDotPackAt12Index u = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using radialDotPackAt12 u
  by_cases h18 : i.val < 24
  · let u : Fin 6 := ⟨i.val-18,by omega⟩
    have he : radialDotPackAt18Index u = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    simpa only [he] using radialDotPackAt18 u
  let u : Fin 6 := ⟨i.val-24,by omega⟩
  have he : radialDotPackAt24Index u = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
  simpa only [he] using radialDotPackAt24 u
theorem radialAnnihilate : reserveRadial * radialF.transpose = 0 := by
  apply integer_annihilation_of_offset_pack reserveRadial radialF radialLeft radialRight
    (2^453) (2^485) (by decide) ?_ ?_ radialOffsetPack radialOffsetReadback ?_ ?_ radialDotPack
  · intro i j
    exact Int.toNat_of_nonneg (radialLeftBounds i j).1
  · intro j k
    exact Int.toNat_of_nonneg (radialRightBounds k j).1
  · intro i k
    calc
      _ ≤ ∑ _ : Fin 48, 2^20 * 2^454 := by
        exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul (radialLeftBounds i j).2 (radialRightBounds k j).2)
      _ = 48*(2^20 * 2^454) := by simp
      _ < _ := by decide +kernel
  · intro i
    have h : (∑ j : Fin 48, radialLeft i j) ≤ 48*2^20 := by
      calc
         _ ≤ ∑ _ : Fin 48, 2^20 := Finset.sum_le_sum (fun j _ => (radialLeftBounds i j).2)
         _ = _ := by simp
    exact (Nat.mul_le_mul_left (2^453) h).trans_lt (by decide +kernel)
#print axioms radialAnnihilate
end RectH3.Generated.Poles_Reserve
