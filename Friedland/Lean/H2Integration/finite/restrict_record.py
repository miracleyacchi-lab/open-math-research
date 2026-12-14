"""Reconcile completed restriction pages against the frozen matrix input.
Only the local product certificates are counted here, not identifications
of their rows with the tangent or the final inverse checks.
"""
from pathlib import Path
import argparse,json,subprocess,sys,tempfile
from replay_rows import sha,here,records,project,write
from restrict_pages import pages
def check(work,out,partial):
    parent='RectRows'
    src=project/'integration'/(parent+'.lean')
    obj=work/(parent+'.olean')
    entry=json.loads((records/'checked.json').read_bytes())['modules'][parent]
    assert entry['leanchecker'] and entry['source_sha256']==sha(src) and entry['olean_sha256']==sha(obj)
    manifest=work/'Restrict.json'
    meta=json.loads(manifest.read_bytes())
    assert len({x for v in meta.values() for x in v['blocks']})==1958
    deps=[src,obj,manifest,here/'templates61.json',here/'core61.json',records/'inverses61.json',
        records/'restricted61.json',here/'restrict_pages.py',here/'restrict_blocks.py',
        here/'schur_rows.py',here/'compact_units.py',here/'emit_rows.py',Path(__file__)]
    params={p.name:sha(p) for p in deps}
    old=json.loads(out.read_text()) if out.exists() else {}
    done=old.get('checks',{}) if old.get('inputs')==params else {}
    table={}
    dirty=set()
    for name,m in meta.items():
        f,g,l,r,k=(work/(name+'.'+e) for e in ('lean','olean','log','ok','kernel'))
        assert sha(f)==m['source']
        if not r.is_file():
            if not partial:raise ValueError('Missing '+name)
            continue
        assert r.read_text()==''.join(sha(a)+'  '+a.name+'\n' for a in (f,g,l))
        report=dict(source=sha(f),object=sha(g),axioms=sha(l),kernel=sha(k),receipt=sha(r),
                    leanchecker=True,products=len(m['blocks']))
        if done.get(name)!=report:
            dirty.add(m['case'])
            subprocess.run([sys.executable,'-B',project/'audit.py',f,l],check=True,stdout=subprocess.DEVNULL)
        table[name]=report
    if dirty:
        with tempfile.TemporaryDirectory() as d:
            exact=pages(sorted(dirty),Path(d),225000)
            assert exact=={n:v for n,v in meta.items() if v['case'] in dirty}
    count=sum(r['products'] for r in table.values())
    complete=sorted({m['case'] for m in meta.values()}-{m['case'] for n,m in meta.items() if n not in table})
    report=dict(inputs=params,checks=table,products=count,total=1958,finished_cases=complete)
    write(out,json.dumps(report,indent=2)+'\n')
    print(count,'of 1958 products,',len(complete),'complete sets of restriction products')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('work',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--partial',action='store_true')
    a=ap.parse_args();check(a.work,a.output,a.partial)
