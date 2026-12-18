#!/usr/bin/env python3
"""Generate the remaining receiver proof skeletons and final grid application.

Paths are explicit so replay can use sources from the fixed repository packet.
The output is unverified until each import and the final module pass Lean.
"""
import argparse,json,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('receipt',type=Path)
p.add_argument('middle_generator',type=Path)
p.add_argument('bank_generator',type=Path)
p.add_argument('wrappers_generator',type=Path)
p.add_argument('middle_template',type=Path)
p.add_argument('tag_template',type=Path)
p.add_argument('receiver_template',type=Path)
p.add_argument('output',type=Path)
q=p.parse_args()
z=json.loads(q.receipt.read_text())
assert tuple(z[k] for k in ('a','b','c','rank'))==(17,76,147,798)
assert set(d['receiver'] for d in z['receivers'])==set(range(17))
q.output.mkdir(parents=True,exist_ok=True)
def emit(out,cmd):
 with out.open('w') as f: subprocess.run([sys.executable,*map(str,cmd)],stdout=f,check=True)
with tempfile.TemporaryDirectory() as tmp:
 one=Path(tmp)/'one.json'
 for rec in z['receivers']:
  g=rec['receiver']
  if g==0:continue
  one.write_text(json.dumps(dict(z,receivers=[rec]),separators=(',',':')))
  emit(q.output/f'PilotA17B76C147R{g}Bank.lean',[q.bank_generator,one])
  emit(q.output/f'PairedCatalogInputA17B76C147MiddleR{g}.lean',
       [q.middle_generator,q.receipt,q.middle_template,'--receiver',g])
  subprocess.run([sys.executable,*map(str,[q.wrappers_generator,q.receipt,q.tag_template,q.receiver_template,
                      '--receiver',g,'--output',q.output])],check=True)
imp='import PairedCatalogPilotReceiver190\n'+''.join(f'import PairedCatalogInputA17B76C147ReceiverR{g}\n' for g in range(1,17))
grid=imp+'''
namespace RectangularH3.SmallWide.Paired186.InputA17B76C147
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186

/-- Complete grid application. All 17 receiver arguments must be
independently proved before this module can be relied on. -/
theorem pilot1776147_grid : GridSpan 17 76 147 (expected 17 76 147) := by
  change GridSpan 17 76 147 798
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
'''+''.join(f'  · exact R{g}.pilot1776147_receiver{g}\n' for g in range(17))+'''
#print axioms pilot1776147_grid
end RectangularH3.SmallWide.Paired186.InputA17B76C147
'''
(q.output/'PairedCatalogInputA17B76C147Grid.lean').write_text(grid)
