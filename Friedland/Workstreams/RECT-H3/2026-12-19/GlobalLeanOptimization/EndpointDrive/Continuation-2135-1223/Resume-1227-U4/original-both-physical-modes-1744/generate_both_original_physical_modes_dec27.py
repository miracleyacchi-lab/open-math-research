from pathlib import Path
import hashlib,json
W=Path(__file__).parent; S=W/'source'
P=S/'U4OriginalNearSquarePhysicalParityGridDec27.lean';B=S/'U4OriginalNearSquareTwoBillsPhysicalSliceGridDec27.lean'
M='U4OriginalV24BothGenuinePhysicalParityAndSliceModesOnTheActualTwoPrefixesDec27'
target=S/(M+'.lean'); assert not (S/(M+'.olean')).exists()
p=P.read_text();b=B.read_text()
# All original declaration bodies remain byte-by-byte; remove only duplicate
# import lines from the second module, which shares actual same Prefix parent.
b='\n'.join(x for x in b.splitlines() if not x.startswith('import '))+'\n'
target.write_text(p+'\n'+b)
names=['tri_twice','billParity','parityGrid','shiftLaw','sendBills','sliceGrid']
(S/('Audit'+M+'.lean')).write_text('import '+M+'\nopen RectangularH3 RectangularH3.Backwards107\n'+'\n'.join('#check @RectangularH3.V24Central.'+n+'\n#print axioms RectangularH3.V24Central.'+n for n in names)+'\n')
data={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in [P,B,target,S/('Audit'+M+'.lean')]}
(W/'both-original-physical-modes-source-index.json').write_text(json.dumps(data,indent=2)+'\n')
print(data)
