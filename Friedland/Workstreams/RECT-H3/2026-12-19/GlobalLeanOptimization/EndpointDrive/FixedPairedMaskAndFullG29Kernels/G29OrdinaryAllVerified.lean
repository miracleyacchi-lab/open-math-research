import G29OrdinaryFastFinal0N32
import G29OrdinaryFastFinal32N32
import G29OrdinaryFastFinal64N32
import G29OrdinaryFastFinal96N32
import G29OrdinaryFastFinal128N32
import G29OrdinaryFastFinal160N32
import G29OrdinaryFastFinal192N32
import G29OrdinaryFastFinal224N32
import G29OrdinaryFastFinal256N32
import G29OrdinaryFastFinal288N32
import G29OrdinaryFastFinal320N32
import G29OrdinaryFastFinal352N32
import G29OrdinaryFastFinal384N32
import G29OrdinaryFastFinal416N32
import G29OrdinaryFastFinal448N32
import G29OrdinaryFastFinal480N32
import G29OrdinaryFastFinal512N32
import G29OrdinaryFastFinal544N32
import G29OrdinaryFastFinal576N31
import G29OrdinaryFastFinal608N8
import G29OrdinaryFastFinal616N16
import G29OrdinaryFastFinal632N32
import G29OrdinaryFastFinal664N32
import G29OrdinaryFastFinal696N32
import G29OrdinaryFastFinal728N32
import G29OrdinaryFastFinal760N32
import G29OrdinaryFastFinal792N32
import G29OrdinaryFastFinal824N32
import G29OrdinaryFastFinal856N32
import G29OrdinaryFastFinal888N32
import G29OrdinaryFastFinal920N32
import G29OrdinaryFastFinal952N32
import G29OrdinaryFastFinal984N32
import G29OrdinaryFastFinal1016N32
import G29OrdinaryFastFinal1048N32
import G29OrdinaryFastFinal1080N23
import G29OrdinaryFastCover
import G29Literal6070Final
import G29Literal6071Final
import Mathlib.Tactic.FinCases

namespace RectangularH3.External.G29
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

private theorem zero607 (k : Fin 2) (j : Fin 1) :
    OrdinaryZeroAt k ⟨607+j.val,by omega⟩ := by
  have hj : j=0 := Fin.eq_zero j
  subst j
  fin_cases k
  · exact ordinaryPhysical607_bank0
  · exact ordinaryPhysical607_bank1

/-- The interval tree gives exact coverage without asking the kernel to
reduce a 1103-by-number-of-runs Boolean search. -/
theorem allOrdinaryPhysicalRows01 (k : Fin 2) (i : Fin 1103) : OrdinaryZeroAt k i := by
  have hi := i.isLt
  by_cases h576 : i.val < 576
  ·
    by_cases h288 : i.val < 288
    ·
      by_cases h128 : i.val < 128
      ·
        by_cases h64 : i.val < 64
        ·
          by_cases h32 : i.val < 32
          ·
            exact (OrdinaryZeroRun.ofFin 0 32 (by decide) ordinary_physical_zero0N32).sound k i (by change 0 ≤ i.val; omega) (by change i.val < 32; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 32 32 (by decide) ordinary_physical_zero32N32).sound k i (by change 32 ≤ i.val; omega) (by change i.val < 64; omega)
        ·
          by_cases h96 : i.val < 96
          ·
            exact (OrdinaryZeroRun.ofFin 64 32 (by decide) ordinary_physical_zero64N32).sound k i (by change 64 ≤ i.val; omega) (by change i.val < 96; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 96 32 (by decide) ordinary_physical_zero96N32).sound k i (by change 96 ≤ i.val; omega) (by change i.val < 128; omega)
      ·
        by_cases h192 : i.val < 192
        ·
          by_cases h160 : i.val < 160
          ·
            exact (OrdinaryZeroRun.ofFin 128 32 (by decide) ordinary_physical_zero128N32).sound k i (by change 128 ≤ i.val; omega) (by change i.val < 160; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 160 32 (by decide) ordinary_physical_zero160N32).sound k i (by change 160 ≤ i.val; omega) (by change i.val < 192; omega)
        ·
          by_cases h224 : i.val < 224
          ·
            exact (OrdinaryZeroRun.ofFin 192 32 (by decide) ordinary_physical_zero192N32).sound k i (by change 192 ≤ i.val; omega) (by change i.val < 224; omega)
          ·
            by_cases h256 : i.val < 256
            ·
              exact (OrdinaryZeroRun.ofFin 224 32 (by decide) ordinary_physical_zero224N32).sound k i (by change 224 ≤ i.val; omega) (by change i.val < 256; omega)
            ·
              exact (OrdinaryZeroRun.ofFin 256 32 (by decide) ordinary_physical_zero256N32).sound k i (by change 256 ≤ i.val; omega) (by change i.val < 288; omega)
    ·
      by_cases h416 : i.val < 416
      ·
        by_cases h352 : i.val < 352
        ·
          by_cases h320 : i.val < 320
          ·
            exact (OrdinaryZeroRun.ofFin 288 32 (by decide) ordinary_physical_zero288N32).sound k i (by change 288 ≤ i.val; omega) (by change i.val < 320; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 320 32 (by decide) ordinary_physical_zero320N32).sound k i (by change 320 ≤ i.val; omega) (by change i.val < 352; omega)
        ·
          by_cases h384 : i.val < 384
          ·
            exact (OrdinaryZeroRun.ofFin 352 32 (by decide) ordinary_physical_zero352N32).sound k i (by change 352 ≤ i.val; omega) (by change i.val < 384; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 384 32 (by decide) ordinary_physical_zero384N32).sound k i (by change 384 ≤ i.val; omega) (by change i.val < 416; omega)
      ·
        by_cases h480 : i.val < 480
        ·
          by_cases h448 : i.val < 448
          ·
            exact (OrdinaryZeroRun.ofFin 416 32 (by decide) ordinary_physical_zero416N32).sound k i (by change 416 ≤ i.val; omega) (by change i.val < 448; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 448 32 (by decide) ordinary_physical_zero448N32).sound k i (by change 448 ≤ i.val; omega) (by change i.val < 480; omega)
        ·
          by_cases h512 : i.val < 512
          ·
            exact (OrdinaryZeroRun.ofFin 480 32 (by decide) ordinary_physical_zero480N32).sound k i (by change 480 ≤ i.val; omega) (by change i.val < 512; omega)
          ·
            by_cases h544 : i.val < 544
            ·
              exact (OrdinaryZeroRun.ofFin 512 32 (by decide) ordinary_physical_zero512N32).sound k i (by change 512 ≤ i.val; omega) (by change i.val < 544; omega)
            ·
              exact (OrdinaryZeroRun.ofFin 544 32 (by decide) ordinary_physical_zero544N32).sound k i (by change 544 ≤ i.val; omega) (by change i.val < 576; omega)
  ·
    by_cases h792 : i.val < 792
    ·
      by_cases h632 : i.val < 632
      ·
        by_cases h608 : i.val < 608
        ·
          by_cases h607 : i.val < 607
          ·
            exact (OrdinaryZeroRun.ofFin 576 31 (by decide) ordinary_physical_zero576N31).sound k i (by change 576 ≤ i.val; omega) (by change i.val < 607; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 607 1 (by decide) zero607).sound k i (by change 607 ≤ i.val; omega) (by change i.val < 608; omega)
        ·
          by_cases h616 : i.val < 616
          ·
            exact (OrdinaryZeroRun.ofFin 608 8 (by decide) ordinary_physical_zero608N8).sound k i (by change 608 ≤ i.val; omega) (by change i.val < 616; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 616 16 (by decide) ordinary_physical_zero616N16).sound k i (by change 616 ≤ i.val; omega) (by change i.val < 632; omega)
      ·
        by_cases h696 : i.val < 696
        ·
          by_cases h664 : i.val < 664
          ·
            exact (OrdinaryZeroRun.ofFin 632 32 (by decide) ordinary_physical_zero632N32).sound k i (by change 632 ≤ i.val; omega) (by change i.val < 664; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 664 32 (by decide) ordinary_physical_zero664N32).sound k i (by change 664 ≤ i.val; omega) (by change i.val < 696; omega)
        ·
          by_cases h728 : i.val < 728
          ·
            exact (OrdinaryZeroRun.ofFin 696 32 (by decide) ordinary_physical_zero696N32).sound k i (by change 696 ≤ i.val; omega) (by change i.val < 728; omega)
          ·
            by_cases h760 : i.val < 760
            ·
              exact (OrdinaryZeroRun.ofFin 728 32 (by decide) ordinary_physical_zero728N32).sound k i (by change 728 ≤ i.val; omega) (by change i.val < 760; omega)
            ·
              exact (OrdinaryZeroRun.ofFin 760 32 (by decide) ordinary_physical_zero760N32).sound k i (by change 760 ≤ i.val; omega) (by change i.val < 792; omega)
    ·
      by_cases h952 : i.val < 952
      ·
        by_cases h856 : i.val < 856
        ·
          by_cases h824 : i.val < 824
          ·
            exact (OrdinaryZeroRun.ofFin 792 32 (by decide) ordinary_physical_zero792N32).sound k i (by change 792 ≤ i.val; omega) (by change i.val < 824; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 824 32 (by decide) ordinary_physical_zero824N32).sound k i (by change 824 ≤ i.val; omega) (by change i.val < 856; omega)
        ·
          by_cases h888 : i.val < 888
          ·
            exact (OrdinaryZeroRun.ofFin 856 32 (by decide) ordinary_physical_zero856N32).sound k i (by change 856 ≤ i.val; omega) (by change i.val < 888; omega)
          ·
            by_cases h920 : i.val < 920
            ·
              exact (OrdinaryZeroRun.ofFin 888 32 (by decide) ordinary_physical_zero888N32).sound k i (by change 888 ≤ i.val; omega) (by change i.val < 920; omega)
            ·
              exact (OrdinaryZeroRun.ofFin 920 32 (by decide) ordinary_physical_zero920N32).sound k i (by change 920 ≤ i.val; omega) (by change i.val < 952; omega)
      ·
        by_cases h1016 : i.val < 1016
        ·
          by_cases h984 : i.val < 984
          ·
            exact (OrdinaryZeroRun.ofFin 952 32 (by decide) ordinary_physical_zero952N32).sound k i (by change 952 ≤ i.val; omega) (by change i.val < 984; omega)
          ·
            exact (OrdinaryZeroRun.ofFin 984 32 (by decide) ordinary_physical_zero984N32).sound k i (by change 984 ≤ i.val; omega) (by change i.val < 1016; omega)
        ·
          by_cases h1048 : i.val < 1048
          ·
            exact (OrdinaryZeroRun.ofFin 1016 32 (by decide) ordinary_physical_zero1016N32).sound k i (by change 1016 ≤ i.val; omega) (by change i.val < 1048; omega)
          ·
            by_cases h1080 : i.val < 1080
            ·
              exact (OrdinaryZeroRun.ofFin 1048 32 (by decide) ordinary_physical_zero1048N32).sound k i (by change 1048 ≤ i.val; omega) (by change i.val < 1080; omega)
            ·
              exact (OrdinaryZeroRun.ofFin 1080 23 (by decide) ordinary_physical_zero1080N23).sound k i (by change 1080 ≤ i.val; omega) (by change i.val < 1103; omega)

theorem both_ordinary_physical_kernels01 (k : Fin 2) :
    (ordinaryMatrix01 k).mulVec (ordinaryCandidate01 k) = 0 :=
  ordinaryCandidate_kernel_of_rows01 k (allOrdinaryPhysicalRows01 k)

theorem block01_surj_from_leading_only
    (hP : ∀ k, Function.Injective (ordinaryLeading01 k).mulVec) :
    Function.Surjective
      (RectangularH3.Packet.wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec :=
  block01_surj_from_leading_and_rows01 hP allOrdinaryPhysicalRows01

#print axioms both_ordinary_physical_kernels01
#print axioms block01_surj_from_leading_only
end
end RectangularH3.External.G29
