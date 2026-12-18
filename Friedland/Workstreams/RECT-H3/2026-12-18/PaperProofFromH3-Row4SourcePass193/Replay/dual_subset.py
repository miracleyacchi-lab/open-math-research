#!/usr/bin/env python3
"""Construct ordinary receivers only in each of the five mixed-ticket formats.
Final grid module takes explicit missing proofs at the exact affected indices.
"""
import json,subprocess,sys,tempfile
from pathlib import Path
repo,out=map(Path,sys.argv[1:])
w=Path(__file__).parent.resolve()
cov=Path('PinnedCoverage')
for row in map(json.loads,(cov/'catalog.jsonl').read_text().splitlines()):
 if not row['multi']:continue
 a,b,c,r=row['format']; fmt=f'A{a}B{b}C{c}';d=out/fmt
 d.mkdir(parents=True,exist_ok=True)
 with tempfile.TemporaryDirectory(dir=d) as tmp:
  tmp=Path(tmp)
  receipt=tmp/'receipt.json'
  with receipt.open('w') as f:subprocess.run([sys.executable,w/'emit_clean_receivers.py',repo,str(a),str(b),str(c)],check=True,stdout=f)
  data=json.loads(receipt.read_text());bad=data['affected_receivers'];good=[x['receiver'] for x in data['receivers']]
  assert sorted(bad+good)==list(range(a)) and set(bad)=={p[0] for p in row['multi']}
  with (d/'selection.json').open('w') as f: subprocess.run([sys.executable,w/'prepare_subset.py',receipt,tmp],check=True,stdout=f)
  for f in [tmp/f'PairedInput{fmt}.lean',tmp/f'PairedInput{fmt}Bands.lean',*(tmp/f'PairedCatalogBundle{fmt}R{g}.lean' for g in good)]:
   (d/f.name).write_bytes(f.read_bytes())
  ns=f'RectangularH3.SmallWide.Paired186.Input{fmt}'
  name=f'PairedCatalogGrid{fmt}FromExceptional'
  q=f'pilot{a}{b}{c}'
  fields=lambda g:f'  r{g} : Nonempty (PairedReceiptCertificate (b:={b}) (c:={c}) roster next\n    (withSplitAddress roster coreWidth tailWidth ink) ({g} : Fin {a}))\n'
  s=''.join(f'import PairedCatalogBundle{fmt}R{g}\n' for g in good)+f'''
namespace {ns}
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Split186

/-- Exact missing receiver certificates, not hypotheses about abstract ranks. -/
structure ExceptionalReceivers : Prop where
'''+''.join(map(fields,bad))+f'''
/-- Combines all concrete ordinary receivers with the two-ticket receivers. -/
theorem {q}_grid_of_exceptional (ex : ExceptionalReceivers) :
    GridSpan {a} {b} {c} (expected {a} {b} {c}) := by
  change GridSpan {a} {b} {c} {r}
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
'''+''.join(f'  · exact '+(f'ex.r{g}' if g in bad else f'R{g}.{q}_receiver{g}')+'\n' for g in range(a))+f'''
#print axioms {q}_grid_of_exceptional
end {ns}
'''
  (d/(name+'.lean')).write_text(s)
 (d/'SCOPE.json').write_text(json.dumps(dict(format=[a,b,c,r],ordinary=good,exceptional=bad,two_ticket_seats=row['multi'],status='draft'),indent=2)+'\n')
 print(fmt,len(good),bad,flush=True)
