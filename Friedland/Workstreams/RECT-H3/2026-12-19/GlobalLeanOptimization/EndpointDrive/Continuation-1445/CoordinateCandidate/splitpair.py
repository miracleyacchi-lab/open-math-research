from pathlib import Path
p=Path(__file__).resolve().parent
t=(p/'BandCoordinatePairKernel1458.lean').read_text()
i=t.index('private theorem fin_id')
j=t.index('private theorem normPivot')
k=t.index('theorem reduced_pair_kernel1458')
end='end RectangularH3.BandCoordinate1458\n'
base=t[:i].replace('private def nn','def nn')
base=base.replace('import BandCoordinateNormPacked1458\n','').replace('import BandNormalizedKernelBridge1200\n','')
(p/'BandCoordinatePairData1458.lean').write_text(base+end)
header='import BandCoordinatePairData1458\nnamespace RectangularH3.BandCoordinate1458\nset_option maxRecDepth 30000\nset_option maxHeartbeats 6000000\n'
(p/'BandCoordinatePairFree1458.lean').write_text(header+t[i:j].replace('private theorem','theorem')+'#print axioms fin_id\n'+end)
(p/'BandCoordinatePairFormula1458.lean').write_text(header+t[j:k].replace('private theorem','theorem')+'#print axioms normPivot\n#print axioms normFree\n'+end)
(p/'BandCoordinatePairKernel1458.lean').write_text('''import BandCoordinatePairFree1458
import BandCoordinatePairFormula1458
import BandCoordinateNormPacked1458
import BandNormalizedKernelBridge1200
namespace RectangularH3.BandCoordinate1458
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] columnEquiv e physical rhs u rawX rawY cell nn
'''+t[k:])
