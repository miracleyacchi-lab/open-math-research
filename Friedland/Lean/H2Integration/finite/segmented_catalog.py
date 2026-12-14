"""Compare bounded square drafts with the original ordered seed catalog.
No Lean or kernel result is inferred from a source comparison.
"""
import argparse,json,re
from pathlib import Path
from group_cases import ANCHOR,BASE,HERE,bundle,grouped,formats,check_table,separate,hashed
from seed_sources import write
from emit_rows import sha

def check(d,w,out):
    plan=HERE.parent/'records/integration/square_groups/seed_sources.json'
    old=json.loads(plan.read_bytes())
    keys,table=formats()
    check_table(d,table)
    if keys!=list(old['cases']):raise ValueError('Catalog order')
    result=dict(mode='segmented source comparison only',kernel_checked=False,original=hashed(plan),
                bounds={'panel':32,'weights':32},helpers={},cases={})
    helpers={'PanelWalk','FinIntervals','PanelSplit'}
    proof_db=json.loads((HERE.parent/'records/integration/checked.json').read_bytes())['modules']
    for n in sorted(helpers):
        h=hashed(d/(n+'.lean'))
        if h!=proof_db[n]['source_sha256'] or not proof_db[n]['leanchecker']:raise ValueError(n)
        result['helpers'][n]=h
    out.mkdir(exist_ok=True,parents=True)
    count=0
    for i,k in enumerate(keys):
        item=old['cases'][k]
        if item['index']!=i or item['parameters']!=list(table[i]):raise ValueError('Wrong case '+k)
        raw=bundle(d,k,w) if k==ANCHOR else grouped(d,w,[k],segmented=True)
        imp,body=separate(raw)
        if [x for x in imp if x not in helpers]!=item['imports']:raise ValueError('Changed arithmetic '+k)
        if k==ANCHOR:
            if sha(raw.encode())!=item['source']:raise ValueError('Changed anchor')
        else:
            if not helpers.issubset(imp):raise ValueError('Missing helper '+k)
            baseline=grouped(d,w,[k])
            if sha(baseline.encode())!=item['source']:raise ValueError('Unmatched original '+k)
            mark='namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close'+k+'\n'
            if mark not in raw or raw.split(mark)[1:]!=baseline.split(mark)[1:]:
                raise ValueError('Changed conclusion '+k)
            if re.findall(r'^def data : Array ℕ := #\[.*?\]\ndef C := [^\n]+',raw,re.M|re.S)!=re.findall(
                    r'^def data : Array ℕ := #\[.*?\]\ndef C := [^\n]+',baseline,re.M|re.S):
                raise ValueError('Changed factors '+k)
            if raw.count('theorem weightRange :')!=1:raise ValueError('Missing weights '+k)
        if re.findall(r'^theorem verified_(\d+_\d+) : compactCheck (\d+) :=',body,re.M)!=[(k,str(i))]:
            raise ValueError('Target '+k)
        if re.search(r'\b(sorry|axiom|native_decide|admit|unsafe)\b',body):raise ValueError(k)
        num=body.count('theorem panel_ok :')
        if num!=table[i][5]:raise ValueError('Panel count '+k)
        dest=BASE if k==ANCHOR else 'SeedGroup'+str(i)
        info=write(out,dest+'.lean',raw)
        info.update(index=i,panels=num)
        result['cases'][k]=info
        count+=num
        print(i,k,info['bytes'],flush=True)
    result['panels']=count
    result['bytes']=sum(v['bytes'] for v in result['cases'].values())
    write(out,'segmented_sources.json',json.dumps(result,indent=2)+'\n')
    print('Source comparison only',len(keys),count,result['bytes'])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('project','numbers','out'):p.add_argument(k,type=Path)
    a=p.parse_args()
    check(a.project,a.numbers,a.out)
