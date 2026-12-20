#!/usr/bin/env python3
"""Generate only the requested BAND pair-annihilation row/cell witnesses.

The Python integers are proposals, never trusted. Lean checks every
scalar interval against the two original imported tables. The literal
A-row theorem and the single matrix composition theorem do the readback.
"""
import hashlib,json,re,sys
from pathlib import Path
base=Path(__file__).resolve().parent
raw=(base/'pilot-exact-nullspaces.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='61a51877c3c5044b113afab1ef8a128b47b6307c4690d810121f040d34015a32'
data=json.loads(raw)['events'][0]
assert (data['stage'],data['m'],data['n'])==('pairs',135,169)
r=int(sys.argv[1]); assert 0<=r<135
f_list=list(range(34)) if len(sys.argv)==2 else [int(v) for v in sys.argv[2:]]
assert all(0<=f<34 for f in f_list)
src=base/'pair-rows'/'source'/f'BandPairPilotRow{r}.lean'
assert list(map(int,re.search(r'#\[([\d, ]+)\]',src.read_text())[1].split(',')))==data['A'][r]
out=base/'numeric-lean'; ns='RectangularH3.LowDeficit.BAND'
template=(out/'BandPairKernelCell00Chunked.lean').read_text()
for f in f_list:
 totals=[sum(data['A'][r][13*i+j]*data['N'][13*i+j][f] for j in range(13)) for i in range(13)]
 assert sum(totals)%1009==0
 s=template.replace('BandPairKernelCompose\n',f'BandPairKernelCompose\nimport BandPairPilotRow{r}\n')
 s=s.replace('BandPairKernelCell00Chunked','BandPairKernelCell'+str(r)+'x'+str(f)+'Chunked')
 s=re.sub(r'(?<!\w)pairPilotRow0(?!\w)',f'pairPilotRow{r}',s)
 s=s.replace('literal_pair_pilot_row0',f'literal_pair_pilot_row{r}')
 s=re.sub(r'(?<=\#\[)[\d,]+(?=\])',','.join(map(str,totals)),s)
 s=s.replace('((13*i+j)*34)',f'((13*i+j)*34+{f})')
 s=s.replace('pairPilot_annihilation_cell0_chunked',f'pairPilot_annihilation_cell{r}x{f}')
 s=s.replace('pairPilotN) 0 0',f'pairPilotN) {r} {f}')
 s=s.replace('of_receipt 0 0',f'of_receipt {r} {f}')
 (out/f'BandPairKernelCell{r}x{f}Chunked.lean').write_text(s)
if set(f_list)==set(range(34)):
 imports=''.join(f'import BandPairKernelCell{r}x{f}Chunked\n' for f in range(34))
 cases=''.join(f'  · exact pairPilot_annihilation_cell{r}x{f}\n' for f in range(34))
 (out/f'BandPairKernelRow{r}Chunked.lean').write_text(imports+f'''
namespace {ns}
open scoped Matrix
theorem pairPilot_annihilation_row{r}_chunked (f : Fin 34) :
    (pilotPairMatrix * pairPilotN) {r} f = 0 := by
  fin_cases f
{cases}end {ns}
''')
