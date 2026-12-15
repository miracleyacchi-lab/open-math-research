from pathlib import Path
import json,sys,importlib.util
base=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location("old_literal",base/'../h3_g50/literal_check.py')
old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
sp2=importlib.util.spec_from_file_location("old_fast",base/'../h3_g50/fast_literal.py')
fast=importlib.util.module_from_spec(sp2);sp2.loader.exec_module(fast)
results=[];seen=set()
for fp in ['cycle_graphs.json','graphs.json']:
 for A,B,C,params in json.loads((base/fp).read_text()):
  M,F,T,detail=params
  key=(A,B,C,tuple(F),tuple(T))
  if key in seen:continue
  seen.add(key)
  for i in range(20):
   z=old.construct(A,B,C,M,F,T,5179+A+B+C+i)
   if z:break
  assert z,(A,B,C)
  print('normalized',A,B,C,z[0],'retry',i,flush=True)
  results.append(z[1])
(base/'literal.json').write_text(json.dumps(results,separators=(',',':')))
for w in results:fast.verify(w)
print('PASS',len(results),flush=True)
