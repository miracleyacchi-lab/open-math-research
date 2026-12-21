from pathlib import Path
import json,sys
d=Path(__file__).parent
v=json.loads(Path(sys.argv[1]).read_text())
def arr(x): return ('#['+','.join(map(arr,x))+']') if isinstance(x,list) else str(x)
for task,AA,BB,rr in [('QN', v['Q'],v['Ntop'], [[(-x)%1009 for x in a] for a in v['AF']]),('LQ',v['L'],v['Q'],[[int(i==j) for j in range(49)] for i in range(49)])]:
 n=len(BB[0]); qq=[[sum(a*b for a,b in zip(x,y))//1009 for y in zip(*BB)] for x in AA]
 base=2**32
 wb=[sum(x*base**j for j,x in enumerate(row)) for row in BB]
 # Separately verify all certificate lanes against the saved numeric input.
 for x,y,z in zip(AA,rr,qq):
  assert sum(a*b for a,b in zip(x,wb))==sum((a+1009*b)*base**j for j,(a,b) in enumerate(zip(y,z)))
 s=(d/'D8W0SavedPivot1331.template').read_text()
 for k,V in [('task',task),('width',str(n)),('A',arr(AA)),('B',arr(BB)),('R',arr(rr)),('Q',arr(qq)),('W',arr(wb))]: s=s.replace('@'+k+'@',V)
 (d/f'D8W0Saved{task}1331.lean').write_text(s)
