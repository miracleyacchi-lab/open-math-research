import G29PackedPaddedTile
namespace RectangularH3.External.G29
noncomputable section
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def plupilotL (i : Fin 1) (k : Fin 35) : Nat := (#[#[136,947,346,684,564,466,709,525,846,790,665,997,55,141,66,39,635,423,20,545,938,199,489,39,567,575,47,417,166,469,768,945,389,406,1]] : Array (Array Nat))[i.val]![k.val]!
def plupilotU (k : Fin 35) (j : Fin 4) : Nat := (#[#[918,762,749,607],#[830,21,16,81],#[192,770,638,117],#[833,349,53,794],#[154,731,958,469],#[802,911,694,36],#[615,350,656,122],#[259,346,817,284],#[477,106,432,775],#[733,21,923,583],#[931,314,256,143],#[696,559,804,648],#[264,956,613,162],#[808,561,137,415],#[408,47,689,353],#[731,276,909,83],#[300,31,272,573],#[727,325,103,850],#[857,335,114,141],#[636,369,958,454],#[501,763,36,143],#[279,210,501,334],#[245,513,204,16],#[746,195,802,516],#[430,934,989,14],#[536,355,316,48],#[394,702,398,197],#[835,891,630,481],#[805,568,776,323],#[464,645,108,93],#[556,697,517,690],#[65,342,34,824],#[208,841,169,969],#[230,839,147,147],#[968,660,992,410]] : Array (Array Nat))[k.val]![j.val]!
def plupilotX (i : Fin 1) : Nat := (#[719] : Array Nat)[i.val]!
def plupilotY (j : Fin 4) : Nat := (#[390,562,73,708] : Array Nat)[j.val]!
def plupilotC (i : Fin 1) (j : Fin 4) : Nat := (#[#[9183,7898,7989,6947]] : Array (Array Nat))[i.val]![j.val]!
def plupilotI (i : Fin 1) : Fin 1103 := ⟨34+i.val,by omega⟩
def plupilotJ (j : Fin 4) : Fin 1103 := ⟨46+j.val,by omega⟩

theorem plupilot_arithmetic :
    ∀ i j, (∑ k, plupilotL i k*plupilotU k j)+1009*1008 < 2^31 ∧
      plupilotX i*plupilotY j+1009*plupilotC i j < 2^31 := by decide +kernel
theorem plupilot_pack :
    (∑ k, pack ((2^31:Nat)^4) (List.ofFn fun i => plupilotL i k) *
      pack (2^31) (List.ofFn (plupilotU k))) +
      1009*packRows (2^31) (fun _ : Fin 1 => fun _ : Fin 4 => 1008) =
    pack ((2^31:Nat)^4) (List.ofFn plupilotX) * pack (2^31) (List.ofFn plupilotY) +
      1009*packRows (2^31) plupilotC := by decide +kernel
#print axioms plupilot_pack
#print axioms plupilot_arithmetic
end
end RectangularH3.External.G29
