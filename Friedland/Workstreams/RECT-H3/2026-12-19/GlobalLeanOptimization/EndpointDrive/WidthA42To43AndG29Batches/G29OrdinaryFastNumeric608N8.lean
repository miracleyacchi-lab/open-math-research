import G29OrdinaryNatFactors
namespace RectangularH3.External.G29
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
def fastTrialPairs0_608_8 : List (Nat × Nat) := [(114, 113), (113, 115), (115, 113), (113, 116), (116, 113), (113, 117), (117, 113), (113, 118)]
theorem fastTrialZero0_608_8 : (fastTrialPairs0_608_8).all
    (fun z => ordinaryDotNatFast01 0 z.1 z.2 == 0) = true := by decide +kernel
#print axioms fastTrialZero0_608_8
def fastTrialPairs1_608_8 : List (Nat × Nat) := [(276, 275), (275, 277), (277, 275), (275, 278), (278, 275), (275, 279), (279, 275), (275, 280)]
theorem fastTrialZero1_608_8 : (fastTrialPairs1_608_8).all
    (fun z => ordinaryDotNatFast01 1 z.1 z.2 == 0) = true := by decide +kernel
#print axioms fastTrialZero1_608_8
end RectangularH3.External.G29
