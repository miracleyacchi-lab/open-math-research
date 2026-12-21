import D8TerminalLocalCheck1
import PackedMatMul1312

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
namespace RectangularH3.LowDeficit.BAND.D8Terminal
open RectangularH3.Packet.G29Packed
open scoped BigOperators
private abbrev base : Nat := 2^32
private abbrev litW0 := lit1
def lW0 (s : Fin 38) : Nat := (#[1,233,72,773,72,563,10,496,672,562,862,419,684,890,18,588,419,526,792,261,816,107,810,850,625,369,214,159,608,710,86,843,876,669,372,746,516,949] : Array Nat)[s.val]!
def rW0 (k : Fin 57) : Nat := (#[435,261,350,54,221,704,535,370,858,561,64,199,5,539,202,525,534,172,704,621,417,258,61,202,317,735,631,690,120,970,276,413,847,687,548,787,3,348,319,189,327,606,991,21,111,226,273,877,652,801,272,774,56,1007,751,843,800] : Array Nat)[k.val]!
def qW0 (k : Fin 57) : Nat := (#[11975,10296,9272,9034,9146,9687,9028,10335,9231,9972,10528,10780,9556,9672,10686,11010,9615,9076,7754,9684,10485,9139,8992,10401,9846,9506,9029,11880,8302,7987,9931,10151,8179,11746,10106,9430,8274,10289,8268,10530,10566,7881,12184,11188,9524,10997,9648,10374,9039,10357,8973,10920,10222,7284,6666,8711,9062] : Array Nat)[k.val]!
theorem litW0_pack :
    (∑ s : Fin 38, lW0 s * litW0 s) =
      pack base (List.ofFn rW0) + 1009 * pack base (List.ofFn qW0) := by
  decide +kernel
theorem lW0_bound (s : Fin 38) : lW0 s < 1009 := by
  fin_cases s <;> decide +kernel
theorem rW0_bound (k : Fin 57) : rW0 k < 1009 := by
  fin_cases k <;> decide +kernel
theorem qW0_bound (k : Fin 57) : rW0 k + 1009*qW0 k < base := by
  fin_cases k <;> decide +kernel
#print axioms litW0_pack
#print axioms lW0_bound
#print axioms rW0_bound
#print axioms qW0_bound
end RectangularH3.LowDeficit.BAND.D8Terminal
