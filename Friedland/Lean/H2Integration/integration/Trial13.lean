import Head13Data
import Head13Slices
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem trialU : testU concreteWords 0 0=true := by decide +kernel
#print axioms trialU
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
