from pathlib import Path
import sys,json
root=Path('/tmp/h3-external-spec/package/G29-BLOCK/evidence')
sys.path.insert(0,str(root))
import g29_25_47_75 as g
from collections import Counter
cert=json.loads(Path('/tmp/h3-g29-integration/block01-side-q.json').read_text())['sides']
r=g.rows((0,1))
i=int(sys.argv[1]);n=int(sys.argv[2])
pairs=[[r[j][:2] for j in cert[str(k)]['physical_ids'][i:i+n]] for k in range(2)]
name=f'G29OrdinaryFastNumeric{i}N{n}'
s='''import G29OrdinaryNatFactors
namespace RectangularH3.External.G29
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
'''
for k in (0,1):
 s+=f'def fastTrialPairs{k}_{i}_{n} : List (Nat × Nat) := {pairs[k]}\n'.replace('[(','[(')
 # Python tuple spelling already matches Lean.
 s+=f'''theorem fastTrialZero{k}_{i}_{n} : (fastTrialPairs{k}_{i}_{n}).all
    (fun z => ordinaryDotNatFast01 {k} z.1 z.2 == 0) = true := by decide +kernel
#print axioms fastTrialZero{k}_{i}_{n}
'''
print(s+'end RectangularH3.External.G29')
