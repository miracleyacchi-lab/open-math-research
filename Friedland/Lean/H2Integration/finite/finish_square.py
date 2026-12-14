"""Combine the 61 verified typed records in the order of the Lean table.
A source is emitted only for records with matching local build receipts.
No conditional or incomplete substitute for a missing case is generated.
"""
from pathlib import Path
import argparse,csv,json,re
from verify_panels import check,hashed,context,FLAGS
from emit_rows import HERE,decode
import subprocess

def formats():
    rows=list(csv.DictReader((HERE/'pending61.csv').read_text().splitlines()))
    raw=json.loads((HERE/'templates61.json').read_bytes())
    keys=[f"{v['a']}_{v['m']}" for v in rows]
    table=[]
    for i,(k,r) in enumerate(zip(keys,rows,strict=True)):
        c=decode(raw[k])['case']
        if i!=int(r['index61']):raise ValueError(k)
        table.append(tuple(c[x] for x in ('a','m','q','h','k','templates','d','seed')))
    if len(set(keys))!=61 or set(keys)!=set(raw):raise ValueError('incomplete index')
    return keys,table

def check_table(d,table):
    s=(d/'Square61.lean').read_text().split('def table : Array Format := #[',1)[1].split(']',1)[0]
    actual=[tuple(map(int,row.split(','))) for row in re.findall('⟨([0-9, ]+)⟩',s)]
    if table!=actual:raise ValueError('Seed or dimension mismatch against Square61.lean')

def endpoint(keys):
    code='import SeedClosing\n'+''.join('import Close'+k+'\n' for k in keys)
    code+='''
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
'''
    for i,k in enumerate(keys):
        code+=f'''
theorem verified_{k} : compactCheck {i} :=
  record_closes _ _ _ _ Close{k}.complete
'''
    code+='''
theorem all_cases : ∀ i,compactCheck i := by
  intro i
  fin_cases i
'''
    code+=''.join('  · exact verified_'+k+'\n' for k in keys)
    code+='''
theorem square_h2 :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 :=
  square_from_compact all_cases
#print axioms all_cases
#print axioms square_h2
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
'''
    return code

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--index-only',action='store_true')
    a=p.parse_args()
    d=a.work.resolve()
    keys,table=formats()
    check_table(d,table)
    print('61 exact tuples, including seeds, match the Lean table.')
    if a.index_only:return
    version=subprocess.check_output(['lean','--version'],cwd=d,text=True).strip()
    for k in keys:
        name='Close'+k
        src=d/(name+'.lean')
        receipt=d/(name+'.panel.json')
        if not receipt.exists():raise SystemExit('Missing kernel receipt: '+name)
        record=json.loads(receipt.read_bytes())
        inputs={'source':hashed(src),'version':version,'flags':FLAGS,'imports':context(d,src.read_text())}
        if record.get('inputs')!=inputs or record.get('leanchecker') is not True:raise ValueError(k)
        for code,suffix in [('olean','.olean'),('axioms','.log'),('replay','.kernel')]:
            if record.get(code)!=hashed(d/(name+suffix)):raise ValueError(k)
    check(d,'SquareEndpoint',endpoint(keys),version)

if __name__=='__main__':main()
