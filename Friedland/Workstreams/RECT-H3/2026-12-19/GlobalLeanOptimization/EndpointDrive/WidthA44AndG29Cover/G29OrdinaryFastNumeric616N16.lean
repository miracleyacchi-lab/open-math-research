import G29OrdinaryNatFactors
namespace RectangularH3.External.G29
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
def fastTrialPairs0_616_16 : List (Nat × Nat) := [(118, 113), (113, 119), (119, 113), (113, 120), (120, 113), (113, 121), (121, 113), (12, 13), (13, 12), (11, 12), (12, 11), (11, 13), (13, 11), (10, 11), (11, 10), (10, 12)]
theorem fastTrialZero0_616_16 : (fastTrialPairs0_616_16).all
    (fun z => ordinaryDotNatFast01 0 z.1 z.2 == 0) = true := by decide +kernel
#print axioms fastTrialZero0_616_16
def fastTrialPairs1_616_16 : List (Nat × Nat) := [(280, 275), (275, 281), (281, 275), (275, 282), (282, 275), (275, 283), (283, 275), (284, 285), (285, 284), (284, 286), (286, 284), (284, 287), (287, 284), (284, 288), (288, 284), (284, 289)]
theorem fastTrialZero1_616_16 : (fastTrialPairs1_616_16).all
    (fun z => ordinaryDotNatFast01 1 z.1 z.2 == 0) = true := by decide +kernel
#print axioms fastTrialZero1_616_16
end RectangularH3.External.G29
