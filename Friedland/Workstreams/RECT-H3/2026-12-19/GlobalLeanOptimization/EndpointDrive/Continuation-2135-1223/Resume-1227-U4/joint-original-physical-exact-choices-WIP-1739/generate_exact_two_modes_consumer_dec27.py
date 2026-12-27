from pathlib import Path
import hashlib,json,re
W=Path(__file__).parent;S=W/'source'
sources=[
 S/'U4OriginalParityEveryNativeCertificateExactlyOneMaximalDeficitDec27.WIP.lean',
 S/'U4OriginalSliceEveryNativeCertificateExactlyOneMinimalDenominatorDec27.WIP.lean',
 S/'U4OriginalExactTwoGeometriesAtEveryActualScopeByOnlyOneCandidateEachDec27.WIP.lean',
 S/'U4OriginalBothPhysicalModesRequireOneExtraSliceUnitAtEvenLAndOddDeficitDec27.WIP.lean'
]
M='U4OriginalBothNativeModesExactOneChoiceEachActualScopeAndNecessaryParityDec27R1'
target=S/(M+'.lean')
assert not (S/(M+'.olean')).exists()
imports='import U4OriginalV24BothGenuinePhysicalParityAndSliceModesOnTheActualTwoPrefixesDec27\nimport ActualLiteral679FA47TrueNineUpperAndShortFiveDegreeFourteenDec26\n'
# Preserve all candidate proofs; only replace unverified import module paths with
# the new single exact physical provider and canonical original G type.
body='\n'.join('\n'.join(x for x in p.read_text().splitlines() if not x.startswith('import '))+'\n' for p in sources)
target.write_text(imports+body)
ns='';checks=[]
for line in body.splitlines():
 if line.startswith('namespace '):ns=line.removeprefix('namespace ')
 if line.startswith('#print axioms '):
  name=ns+'.'+line.removeprefix('#print axioms ')
  checks+=['#check @'+name,'#print axioms '+name]
audit=S/('Audit'+M+'.lean')
audit.write_text('import '+M+'\nopen RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd\n'+'\n'.join(checks)+'\n')
data={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in sources+[target,audit]}
(W/'exact-two-modes-consumer-source-index.json').write_text(json.dumps(data,indent=2)+'\n')
print(data)
