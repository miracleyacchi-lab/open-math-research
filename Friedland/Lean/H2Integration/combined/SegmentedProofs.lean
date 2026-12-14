import LiftOriginal
import CheckSmallA
import PartCheckClip
import ArchivedCheckBin1800
import ArchivedCheckBin2025
import ArchivedCheckBin2048
import ArchivedCheckBin2197
import ArchivedDiag2352
import ArchivedDiag2475
import PartArchivedDiag2548
import PartArchivedDiag2560
import PartArchivedMinor2744
import Old2890
import Old2916
import Old2925
import Old3150
import Old3179
import Old3328
import Old3375
import Old3468
import Old3584
import Old3757
import Old3969
import Old4046
import Wide4212
namespace ResearchVerification.Friedland.SquareH2.Collected
open SquareWidthAnchors _root_.Friedland.Binary
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem witness1728 : BoundedSquare 12 12 :=
  LiftTwo.bounded 12 12 Ex1728.P 1833 Ex1728.ops (by decide) (by decide) Ex1728.check

theorem witness1800 : BoundedSquare 8 15 :=
  LiftTwo.bounded 8 15 Ex1800.P 1899 Ex1800.ops (by decide) (by decide) Ex1800.check

theorem witness1000 : BoundedSquare 10 10 :=
  LiftTwo.bounded 10 10 Ex1000.P 1075 Ex1000.ops (by decide) (by decide) Ex1000.check

theorem witness2048 : BoundedSquare 8 16 :=
  LiftTwo.bounded 8 16 Ex2048.P 2157 Ex2048.ops (by decide) (by decide) Ex2048.check

theorem witness648 : BoundedSquare 8 9 :=
  LiftTwo.bounded 8 9 Ex648.P 701 Ex648.ops (by decide) (by decide) Ex648.check

theorem witness800 : BoundedSquare 8 10 :=
  LiftTwo.bounded 8 10 Ex800.P 866 Ex800.ops (by decide) (by decide) Ex800.check

theorem witness900 : BoundedSquare 9 10 :=
  LiftTwo.bounded 9 10 Ex900.P 969 Ex900.ops (by decide) (by decide) Ex900.check

theorem witness1296 : BoundedSquare 9 12 :=
  LiftTwo.bounded 9 12 Ex1296.P 1384 Ex1296.ops (by decide) (by decide) Ex1296.check

theorem witness1331 : BoundedSquare 11 11 :=
  LiftTwo.bounded 11 11 Ex1331.P 1418 Ex1331.ops (by decide) (by decide) Ex1331.check

theorem witness729 : BoundedSquare 9 9 :=
  LiftTwo.bounded 9 9 Ex729.P 790 Ex729.ops (by decide) (by decide) Ex729.check

theorem witness1089 : BoundedSquare 9 11 :=
  LiftTwo.bounded 9 11 Ex1089.P 1166 Ex1089.ops (by decide) (by decide) Ex1089.check

theorem witness2025 : BoundedSquare 9 15 :=
  LiftTwo.bounded 9 15 Ex2025.P 2141 Ex2025.ops (by decide) (by decide) Ex2025.check

theorem witness1584 : BoundedSquare 11 12 :=
  LiftTwo.bounded 11 12 Ex1584.P 1679 Ex1584.ops (by decide) (by decide) Ex1584.check

theorem big2197 : BoundedSquare 13 13 :=
  LiftTwo.bounded 13 13 Ex2197.P 2320 Ex2197.ops (by decide) (by decide) Ex2197.check

theorem rank2352 : BoundedSquare 12 14 :=
  LiftTwo.of_trim 12 14 Diag2352.P 50 Diag2352.tail 1998 Diag2352.ops
    (by decide) (by decide) Diag2352.check

theorem rank2475 : BoundedSquare 11 15 :=
  LiftTwo.of_trim 11 15 Diag2475.P 53 Diag2475.tail 2160 Diag2475.ops
    (by decide) (by decide) Diag2475.check

theorem rank2548 : BoundedSquare 13 14 :=
  LiftTwo.of_trim 13 14 Diag2548.P 53 Diag2548.tail 2153 Diag2548.ops
    (by decide) (by decide) Diag2548.check

theorem rank2560 : BoundedSquare 10 16 :=
  LiftTwo.of_trim 10 16 Diag2560.P 54 Diag2560.tail 2267 Diag2560.ops
    (by decide) (by decide) Diag2560.check

theorem rank2744 : BoundedSquare 14 14 := by
  apply LiftTwo.of_kernel 14 14 Minor2744.P (by decide) (by decide)
  exact selected_kernel 14 14 14 69 Minor2744.P 55 Minor2744.tail 56 Minor2744.sel
    39 Minor2744.ops (by decide) Minor2744.check

theorem rank2816 : BoundedSquare 11 16 := by
  apply LiftTwo.of_kernel 11 16 Short2816.P (by decide) (by decide)
  exact Clip16.kernel Short2816.P Short2816.tail Short2816.sel Short2816.ops Short2816.check

theorem rank3150 : BoundedSquare 14 15 := by
  apply LiftTwo.of_kernel 14 15 Cut3150.P (by decide) (by decide)
  exact selected_kernel 14 15 15 75 Cut3150.P 61 Cut3150.tail 61 Cut3150.sel 42 Cut3150.ops (by decide) Cut3150.check

theorem rank4046 : BoundedSquare 14 17 := by
  apply LiftTwo.of_kernel 14 17 Cut4046.P (by decide) (by decide)
  exact selected_kernel 14 17 17 88 Cut4046.P 74 Cut4046.tail 81 Cut4046.sel 42 Cut4046.ops (by decide) Cut4046.check

theorem rank3375 : BoundedSquare 15 15 := by
  apply LiftTwo.of_kernel 15 15 Cut3375.P (by decide) (by decide)
  exact selected_kernel 15 15 15 79 Cut3375.P 64 Cut3375.tail 70 Cut3375.sel 39 Cut3375.ops (by decide) Cut3375.check

theorem rank3584 : BoundedSquare 14 16 := by
  apply LiftTwo.of_kernel 14 16 Cut3584.P (by decide) (by decide)
  exact selected_kernel 14 16 16 82 Cut3584.P 68 Cut3584.tail 106 Cut3584.sel 28 Cut3584.ops (by decide) Cut3584.check

theorem rank3468 : BoundedSquare 12 17 := by
  apply LiftTwo.of_kernel 12 17 Cut3468.P (by decide) (by decide)
  exact selected_kernel 12 17 17 79 Cut3468.P 67 Cut3468.tail 70 Cut3468.sel 42 Cut3468.ops (by decide) Cut3468.check

theorem rank2890 : BoundedSquare 10 17 := by
  apply LiftTwo.of_kernel 10 17 Cut2890.P (by decide) (by decide)
  exact selected_kernel 10 17 17 69 Cut2890.P 59 Cut2890.tail 65 Cut2890.sel 38 Cut2890.ops (by decide) Cut2890.check

theorem rank2916 : BoundedSquare 9 18 := by
  apply LiftTwo.of_kernel 9 18 Cut2916.P (by decide) (by decide)
  exact selected_kernel 9 18 18 68 Cut2916.P 59 Cut2916.tail 55 Cut2916.sel 46 Cut2916.ops (by decide) Cut2916.check

theorem rank3179 : BoundedSquare 11 17 := by
  apply LiftTwo.of_kernel 11 17 Cut3179.P (by decide) (by decide)
  exact selected_kernel 11 17 17 74 Cut3179.P 63 Cut3179.tail 66 Cut3179.sel 41 Cut3179.ops (by decide) Cut3179.check

theorem rank2925 : BoundedSquare 13 15 := by
  apply LiftTwo.of_kernel 13 15 Cut2925.P (by decide) (by decide)
  exact selected_kernel 13 15 15 72 Cut2925.P 54 Cut2925.tail 47 Cut2925.sel 47 Cut2925.ops (by decide) Cut2925.check

theorem rank3757 : BoundedSquare 13 17 := by
  apply LiftTwo.of_kernel 13 17 Cut3757.P (by decide) (by decide)
  exact selected_kernel 13 17 17 84 Cut3757.P 71 Cut3757.tail 61 Cut3757.sel 52 Cut3757.ops (by decide) Cut3757.check

theorem rank3969 : BoundedSquare 9 21 := by
  apply LiftTwo.of_kernel 9 21 Cut3969.P (by decide) (by decide)
  exact selected_kernel 9 21 21 81 Cut3969.P 73 Cut3969.tail 73 Cut3969.sel 49 Cut3969.ops (by decide) Cut3969.check

theorem rank3328 : BoundedSquare 13 16 := by
  apply LiftTwo.of_kernel 13 16 Cut3328.P (by decide) (by decide)
  exact selected_kernel 13 16 16 78 Cut3328.P 65 Cut3328.tail 71 Cut3328.sel 39 Cut3328.ops (by decide) Cut3328.check

theorem rank4212 : BoundedSquare 13 18 := by
  apply LiftTwo.of_kernel 13 18 Cut4212.P (by decide) (by decide)
  exact Wide.selected_kernel 13 18 18 90 Cut4212.P 77 Cut4212.tail 106 Cut4212.sel 34 Cut4212.ops (by decide) Cut4212.check

end ResearchVerification.Friedland.SquareH2.Collected
