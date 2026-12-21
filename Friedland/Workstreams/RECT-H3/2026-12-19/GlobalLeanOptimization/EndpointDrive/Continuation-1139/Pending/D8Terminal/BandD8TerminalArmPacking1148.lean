import BandD8WidePairCore1139
import BandD8TerminalRaw1142
import BandD8TerminalFactors1141
import G29PackedProductRow

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix RectangularH3.Packet.G29Packed D8WidePair1139
open scoped Matrix BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev d8 := case3aD8Input1104
private abbrev mark436 : Fin d8.r := ⟨436,by decide⟩
private abbrev radix : ℕ := 2^32

def PhysicalArm (i : J) (k : U) : F :=
  case3aD8C1104 pairBasis mark436 (readRow i) k
def Mask (q : Fin 13 × Fin 38) : Prop :=
  pairBasisWord q &&& bandWideMask1139 57 = pairBasisWord q
instance (q : Fin 13 × Fin 38) : Decidable (Mask q) := inferInstanceAs (Decidable (_ = _))

private def qData : Array (Array ℕ) := #[#[2669,2875,2132,2769,1204,2243,2031,2539,1644,2384,2163,2343,2770,2092,3056,1438,2417,2139,2492,1719,2544,2633,1643,1013,2273,2030,1856,1881,2100,2309,1775,1955,1750,2616,1575,2588,1874,1653,2137,2062,2137,1886,2785,1642,2257,2111,2521,3301,1872,2612,3057,2153,1725,2804,2567,1851,1811],#[10970,9042,9781,8811,9181,10425,8050,11097,7650,8178,10386,9924,9900,10441,10072,9506,9764,9554,9352,10657,10473,8302,8812,10020,8645,8632,10062,10885,9926,8308,8365,10755,7430,12488,8948,9522,9594,8954,8874,10668,9731,7233,12616,11795,8574,10928,9178,9922,7879,10217,10643,10167,10915,8520,8652,9288,8715],#[8834,9359,10916,6634,9948,10837,10571,9074,9563,10106,9106,8356,8971,9110,10605,10577,9948,9294,8528,9307,11354,8053,10156,9193,9375,8723,12374,11525,8403,9294,7370,8115,9296,8312,9637,9010,8795,9864,8701,9707,8857,8325,11404,9251,8968,11220,8814,7305,9341,8676,10903,8592,10691,9753,9090,8287,7519],#[9593,10847,10266,8787,9349,7006,10658,10451,10605,7496,7419,10189,8276,9097,10806,10171,9634,9674,10359,9717,10252,8755,9659,8754,9961,9536,10578,8639,10401,9319,9988,11207,9007,8951,7572,10499,7957,10208,10052,9608,11746,10001,8401,8950,7069,9782,10050,10381,8317,8924,9565,8149,10565,12010,11214,9858,10163],#[9701,10094,8446,8534,10473,8578,11731,9334,8359,9870,9161,9889,8743,9070,7924,11111,10670,9222,7440,12181,10231,10272,9224,8577,9469,9915,8710,9769,8557,10571,10028,10240,8997,12296,8596,8158,10846,9509,9476,8947,7410,8379,11248,9214,9000,9208,11481,9983,8246,9449,8289,8592,8784,9728,8087,9987,9338],#[7616,11025,8971,8608,9435,8252,9299,10886,8301,8488,9256,10804,11110,10945,9588,10407,9626,9636,8208,8697,10492,9204,11165,9150,10989,9643,9508,7940,10070,9625,9867,9015,9919,8342,8753,10829,7964,9395,9055,11082,9048,8724,8844,9175,9007,7698,9660,10114,9323,8049,9203,8458,11038,8220,7715,11019,9764],#[10611,8568,10573,9380,7999,7865,10871,8847,9946,9218,8528,9109,9959,8667,10720,9155,9409,11255,9709,8923,8936,10840,8360,9407,7848,9296,8622,10476,10467,8839,10440,10893,9725,8007,8078,10105,9765,11127,8328,9930,9106,8880,9354,8264,10165,7689,9157,9785,8724,8884,10570,7860,8276,9848,11287,10603,9581],#[9855,8051,9673,9119,11230,11162,8603,7988,8005,9220,9212,9907,9423,9795,9364,8518,9519,6397,9051,10499,8882,10167,11028,9538,10012,8150,8526,9131,9174,9204,8956,7971,9103,10866,10224,10701,6961,9292,10348,9116,7805,7904,9930,10109,10991,9383,11246,10124,7784,10071,8689,9057,10159,8331,10036,10461,7986],#[10484,10061,8433,9668,9559,9836,10452,8856,10803,9458,8378,8230,9621,8745,9177,10321,9429,9157,10545,8902,10209,9679,8795,11440,9524,9876,10430,7281,8623,8856,11666,7315,11159,10175,10867,9075,10543,8263,9732,8640,9618,8703,7473,11083,9323,10017,7888,6288,8912,9555,10575,9726,8687,9841,8381,9244,10467],#[8732,8437,8852,9773,9503,9195,8587,10363,9379,9219,8210,9717,9705,9191,7165,9842,10660,10386,10177,9458,10943,9841,11090,10112,8756,8705,10118,9744,9002,8198,10396,8818,8911,7909,8874,11385,10199,11503,9313,10005,9240,8090,10376,9616,8431,8128,9475,8708,8649,9074,10873,8114,10062,9902,10065,8412,10042],#[11432,9820,9129,10603,8935,8220,10593,10037,9386,10332,10020,10750,9433,7787,9231,8791,9467,9914,8862,9120,9752,9317,11180,9803,8780,9438,8823,9522,9855,9375,9068,8972,9831,9982,9083,9513,7701,8301,9137,9091,9425,10241,8068,10426,11302,10261,9142,10227,9350,9935,10779,8693,9142,12264,8757,8436,11396]]
private def quot (i : J) (k : U) : ℕ := (qData[i.val]!)[k.val]! % 40000
private def res (i : J) (k : U) : ℕ := (selectedArm i k).val

private theorem fit (i : J) (k : U) : res i k + 1009 * quot i k < radix := by
  have ha := ZMod.val_lt (selectedArm i k)
  have h : quot i k < 40000 := Nat.mod_lt _ (by decide)
  change _ < 4294967296
  omega

def firstSupport (i : J) (hi : (readRow i).val<12) (s : Fin 38) : Fin 13 × Fin 38 :=
  (⟨(readRow i).val+1,by omega⟩,s)
def secondSupport (i : J) (s : Fin 13) : Fin 13 × Fin 38 :=
  (s,⟨(readRow i).val-11,by have := (readRow i).isLt; omega⟩)

def FirstPacked (i : J) (hi : (readRow i).val<12) : Prop :=
  (∑ s : Fin 38, (y436 s).val * pairBasisWord (firstSupport i hi s)) =
    pack radix (List.ofFn (res i)) + 1009 * pack radix (List.ofFn (quot i))
def SecondPacked (i : J) : Prop :=
  (∑ s : Fin 13, (x436 s).val * pairBasisWord (secondSupport i s)) =
    pack radix (List.ofFn (res i)) + 1009 * pack radix (List.ofFn (quot i))
instance (i : J) (h : (readRow i).val<12) : Decidable (FirstPacked i h) :=
  inferInstanceAs (Decidable (_ = _))
instance (i : J) : Decidable (SecondPacked i) := inferInstanceAs (Decidable (_ = _))

theorem checked_first_arm (i : J) (hi : (readRow i).val<12)
    (hm : ∀ s, Mask (firstSupport i hi s)) (hp : FirstPacked i hi) (k : U) :
    PhysicalArm i k = selectedArm i k := by
  have hpack (s : Fin 38) :=
    (pairBasisWord_checked _ (hm s)).1
  have hbound (k : U) :
      (∑ s, (y436 s).val * pairBasisDigit (firstSupport i hi s) k) < radix := by
    calc
      _ ≤ ∑ _s : Fin 38, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (ZMod.val_lt (y436 s)))
          (Nat.le_of_lt ((pairBasisWord_checked _ (hm s)).2 k))
      _ = 38*(1009*1024) := by simp
      _ < radix := by decide
  unfold FirstPacked at hp
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    (fun s => (y436 s).val) (fun s => pairBasisDigit (firstSupport i hi s))
    (res i) (quot i) hbound (fun k => ZMod.val_lt (selectedArm i k)) (fit i)
    (by simp only [hpack]; exact hp) k
  change (case3aD8Retained1104 mark436).mulVec (fun q => pairBasis q k) (readRow i) = _
  rw [case3aD8Retained_apply1104, dif_pos hi]
  simpa only [res, ZMod.natCast_zmod_val, y436_actual, firstSupport, pairBasis_entry] using hh

theorem checked_second_arm (i : J) (hi : ¬ (readRow i).val<12)
    (hm : ∀ s, Mask (secondSupport i s)) (hp : SecondPacked i) (k : U) :
    PhysicalArm i k = selectedArm i k := by
  have hpack (s : Fin 13) :=
    (pairBasisWord_checked _ (hm s)).1
  have hbound (k : U) :
      (∑ s, (x436 s).val * pairBasisDigit (secondSupport i s) k) < radix := by
    calc
      _ ≤ ∑ _s : Fin 13, 1009*1024 := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul (Nat.le_of_lt (ZMod.val_lt (x436 s)))
          (Nat.le_of_lt ((pairBasisWord_checked _ (hm s)).2 k))
      _ = 13*(1009*1024) := by simp
      _ < radix := by decide
  unfold SecondPacked at hp
  have hh := zmod_product_row_of_exact_pack (B:=radix) (p:=1009) (by decide)
    (fun s => (x436 s).val) (fun s => pairBasisDigit (secondSupport i s))
    (res i) (quot i) hbound (fun k => ZMod.val_lt (selectedArm i k)) (fit i)
    (by simp only [hpack]; exact hp) k
  change (case3aD8Retained1104 mark436).mulVec (fun q => pairBasis q k) (readRow i) = _
  rw [case3aD8Retained_apply1104, dif_neg hi]
  simpa only [res, ZMod.natCast_zmod_val, x436_actual, secondSupport, pairBasis_entry] using hh

#print axioms checked_first_arm
#print axioms checked_second_arm
end RectangularH3.LowDeficit.BAND.D8Terminal
