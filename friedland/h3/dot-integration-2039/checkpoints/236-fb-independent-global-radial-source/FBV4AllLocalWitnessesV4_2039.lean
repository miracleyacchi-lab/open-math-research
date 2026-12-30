import FBV4Pair00PackedLocalBridgeV4_2039
import FBV4Pair01PackedLocalBridgeV4_2039
import FBV4Pair08PackedLocalBridgeV4_2039
import FBV4Pair09PackedLocalBridgeV4_2039
import FBV4Pair02LocalBridgeV4_2039
import FBV4Pair05LocalBridgeV4_2039
import FBV4Pair27LocalBridgeV4_2039
import FBV4SingletonDistinctLocalV4_2039
import FBV4SingletonSameLocalV4_2039
import FBV4SingletonFreeLocalV4_2039

/- Source-only EXACT original 19-witness assembly. This module does not
   rerun an accepted rank test. For pairs00/01/08/09 the unchanged fixed
   packed certificate proof must first be kernel accepted; other types
   use genuine structural source or actual pair02 proof. -/
namespace RectangularH3.FBOriginalV24
theorem v4_all_local_witnesses:∀p:Fin 19,V4LocalWitness p:=by
  intro p
  fin_cases p
  · exact V4Pair00LocalBridge.actual_pair00_local
  · exact V4Pair01LocalBridge.actual_pair01_local
  · exact V4Pair02LocalBridge.actual_pair02_local
  · exact v4_local_pair3_distinct
  · exact v4_local_pair4_same
  · exact v4_local_pair5_marked_singleton
  · exact v4_local_pair6_free
  · exact v4_local_pair7_same
  · exact V4Pair08LocalBridge.actual_pair08_local
  · exact V4Pair09LocalBridge.actual_pair09_local
  · exact v4_local_pair10_marked_singleton
  · exact v4_local_pair11_marked_singleton
  · exact v4_local_pair12_distinct
  · exact v4_local_pair13_same
  · exact v4_local_pair14_distinct
  · exact v4_local_pair15_distinct
  · exact v4_local_pair16_distinct
  · exact v4_local_pair17_distinct
  · exact v4_local_pair18_same
#print axioms v4_all_local_witnesses
end RectangularH3.FBOriginalV24
