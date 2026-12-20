import PolesPackedAug1OffsetChunk0_00
import PolesPackedAug1OffsetChunk0_06
import PolesPackedAug1OffsetChunk0_12
import PolesPackedAug1OffsetChunk0_18
import PolesPackedAug1OffsetChunk0_24
import PolesPackedAug1OffsetChunk0_30
import PolesPackedAug1OffsetChunk0_36
import PolesPackedAug1OffsetChunk0_42
import PolesPackedAug1OffsetChunk1_00
import PolesPackedAug1OffsetChunk2_00
import PolesPackedAug1OffsetChunk2_06
import PolesPackedAug1OffsetChunk2_12
import PolesPackedAug1OffsetChunk2_18
import PolesPackedAug1OffsetChunk2_24
import PolesPackedAug1OffsetChunk2_30
import PolesPackedAug1OffsetChunk2_36
import PolesPackedAug1OffsetChunk2_42
import PolesPackedAug1OffsetChunk3_00
import PolesPackedAug1OffsetChunk3_06
import PolesPackedAug1OffsetChunk3_12
import PolesPackedAug1OffsetChunk3_18
import PolesPackedAug1OffsetChunk3_24
import PolesPackedAug1OffsetChunk3_30
import PolesPackedAug1OffsetChunk3_36
import PolesPackedAug1OffsetChunk3_42
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open scoped BigOperators
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 512
theorem aug1LeftBounds (i : Fin 43) : ∀ j : Fin 48, 0 ≤ aug1A i j ∧ aug1Left i j ≤ 2^20 := by
  by_cases h0 : i.val < 6
  · let u : Fin 6 := ⟨i.val-0,by omega⟩
    have he : aug1LeftBoundsAt00Index u = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt00 u
  by_cases h6 : i.val < 12
  · let u : Fin 6 := ⟨i.val-6,by omega⟩
    have he : aug1LeftBoundsAt06Index u = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt06 u
  by_cases h12 : i.val < 18
  · let u : Fin 6 := ⟨i.val-12,by omega⟩
    have he : aug1LeftBoundsAt12Index u = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt12 u
  by_cases h18 : i.val < 24
  · let u : Fin 6 := ⟨i.val-18,by omega⟩
    have he : aug1LeftBoundsAt18Index u = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt18 u
  by_cases h24 : i.val < 30
  · let u : Fin 6 := ⟨i.val-24,by omega⟩
    have he : aug1LeftBoundsAt24Index u = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt24 u
  by_cases h30 : i.val < 36
  · let u : Fin 6 := ⟨i.val-30,by omega⟩
    have he : aug1LeftBoundsAt30Index u = i := by apply Fin.ext; change 30+(i.val-30)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt30 u
  by_cases h36 : i.val < 42
  · let u : Fin 6 := ⟨i.val-36,by omega⟩
    have he : aug1LeftBoundsAt36Index u = i := by apply Fin.ext; change 36+(i.val-36)=i.val; omega
    simpa only [he] using aug1LeftBoundsAt36 u
  let u : Fin 1 := ⟨i.val-42,by omega⟩
  have he : aug1LeftBoundsAt42Index u = i := by apply Fin.ext; change 42+(i.val-42)=i.val; omega
  simpa only [he] using aug1LeftBoundsAt42 u

theorem aug1RightBounds (i : Fin 6) : ∀ j : Fin 48, 0 ≤ aug1F i j + (2^453 : ℤ) ∧ aug1Right j i ≤ 2^454 := by
  let u : Fin 6 := ⟨i.val-0,by omega⟩
  have he : aug1RightBoundsAt00Index u = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
  simpa only [he] using aug1RightBoundsAt00 u

theorem aug1OffsetReadback (j : Fin 48) : pack (2^485) (List.ofFn (aug1Right j)) = aug1OffsetPack j := by
  by_cases h0 : j.val < 6
  · let u : Fin 6 := ⟨j.val-0,by omega⟩
    have he : aug1OffsetReadbackAt00Index u = j := by apply Fin.ext; change 0+(j.val-0)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt00 u
  by_cases h6 : j.val < 12
  · let u : Fin 6 := ⟨j.val-6,by omega⟩
    have he : aug1OffsetReadbackAt06Index u = j := by apply Fin.ext; change 6+(j.val-6)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt06 u
  by_cases h12 : j.val < 18
  · let u : Fin 6 := ⟨j.val-12,by omega⟩
    have he : aug1OffsetReadbackAt12Index u = j := by apply Fin.ext; change 12+(j.val-12)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt12 u
  by_cases h18 : j.val < 24
  · let u : Fin 6 := ⟨j.val-18,by omega⟩
    have he : aug1OffsetReadbackAt18Index u = j := by apply Fin.ext; change 18+(j.val-18)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt18 u
  by_cases h24 : j.val < 30
  · let u : Fin 6 := ⟨j.val-24,by omega⟩
    have he : aug1OffsetReadbackAt24Index u = j := by apply Fin.ext; change 24+(j.val-24)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt24 u
  by_cases h30 : j.val < 36
  · let u : Fin 6 := ⟨j.val-30,by omega⟩
    have he : aug1OffsetReadbackAt30Index u = j := by apply Fin.ext; change 30+(j.val-30)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt30 u
  by_cases h36 : j.val < 42
  · let u : Fin 6 := ⟨j.val-36,by omega⟩
    have he : aug1OffsetReadbackAt36Index u = j := by apply Fin.ext; change 36+(j.val-36)=j.val; omega
    simpa only [he] using aug1OffsetReadbackAt36 u
  let u : Fin 6 := ⟨j.val-42,by omega⟩
  have he : aug1OffsetReadbackAt42Index u = j := by apply Fin.ext; change 42+(j.val-42)=j.val; omega
  simpa only [he] using aug1OffsetReadbackAt42 u

theorem aug1DotPack (i : Fin 43) : (∑ j : Fin 48, aug1Left i j * aug1OffsetPack j) =
    pack (2^485) (List.ofFn (fun _ : Fin 6 => 2^453 * ∑ j : Fin 48, aug1Left i j)) := by
  by_cases h0 : i.val < 6
  · let u : Fin 6 := ⟨i.val-0,by omega⟩
    have he : aug1DotPackAt00Index u = i := by apply Fin.ext; change 0+(i.val-0)=i.val; omega
    simpa only [he] using aug1DotPackAt00 u
  by_cases h6 : i.val < 12
  · let u : Fin 6 := ⟨i.val-6,by omega⟩
    have he : aug1DotPackAt06Index u = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    simpa only [he] using aug1DotPackAt06 u
  by_cases h12 : i.val < 18
  · let u : Fin 6 := ⟨i.val-12,by omega⟩
    have he : aug1DotPackAt12Index u = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using aug1DotPackAt12 u
  by_cases h18 : i.val < 24
  · let u : Fin 6 := ⟨i.val-18,by omega⟩
    have he : aug1DotPackAt18Index u = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    simpa only [he] using aug1DotPackAt18 u
  by_cases h24 : i.val < 30
  · let u : Fin 6 := ⟨i.val-24,by omega⟩
    have he : aug1DotPackAt24Index u = i := by apply Fin.ext; change 24+(i.val-24)=i.val; omega
    simpa only [he] using aug1DotPackAt24 u
  by_cases h30 : i.val < 36
  · let u : Fin 6 := ⟨i.val-30,by omega⟩
    have he : aug1DotPackAt30Index u = i := by apply Fin.ext; change 30+(i.val-30)=i.val; omega
    simpa only [he] using aug1DotPackAt30 u
  by_cases h36 : i.val < 42
  · let u : Fin 6 := ⟨i.val-36,by omega⟩
    have he : aug1DotPackAt36Index u = i := by apply Fin.ext; change 36+(i.val-36)=i.val; omega
    simpa only [he] using aug1DotPackAt36 u
  let u : Fin 1 := ⟨i.val-42,by omega⟩
  have he : aug1DotPackAt42Index u = i := by apply Fin.ext; change 42+(i.val-42)=i.val; omega
  simpa only [he] using aug1DotPackAt42 u
theorem aug1Annihilate : aug1A * aug1F.transpose = 0 := by
  apply integer_annihilation_of_offset_pack aug1A aug1F aug1Left aug1Right
    (2^453) (2^485) (by decide) ?_ ?_ aug1OffsetPack aug1OffsetReadback ?_ ?_ aug1DotPack
  · intro i j
    exact Int.toNat_of_nonneg (aug1LeftBounds i j).1
  · intro j k
    exact Int.toNat_of_nonneg (aug1RightBounds k j).1
  · intro i k
    calc
      _ ≤ ∑ _ : Fin 48, 2^20 * 2^454 := by
        exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul (aug1LeftBounds i j).2 (aug1RightBounds k j).2)
      _ = 48*(2^20 * 2^454) := by simp
      _ < _ := by decide +kernel
  · intro i
    have h : (∑ j : Fin 48, aug1Left i j) ≤ 48*2^20 := by
      calc
         _ ≤ ∑ _ : Fin 48, 2^20 := Finset.sum_le_sum (fun j _ => (aug1LeftBounds i j).2)
         _ = _ := by simp
    exact (Nat.mul_le_mul_left (2^453) h).trans_lt (by decide +kernel)
#print axioms aug1Annihilate
end RectH3.Generated.Poles_Reserve
