"""Bind rectangular-product build receipts to the archived matrix hashes."""
from pathlib import Path
import argparse,subprocess as sp,sys,json
from replay_rows import sha,here,records,project,write
from schur_rows import inputs,render,decode,digest

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser()
    ap.add_argument('work',type=Path)
    ap.add_argument('data',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('keys',nargs='+')
    ap.add_argument('--partial',action='store_true',help='Keep only completed products, including interrupted cases.')
    args=ap.parse_args()
    src=project/'integration'/'RectRows.lean'
    obj=args.work/'RectRows.olean'
    assert src.is_file() and obj.is_file()
    mod=json.loads((records/'checked.json').read_text())['modules']['RectRows']
    assert mod['leanchecker'] and mod['olean_sha256']==sha(obj) and mod['source_sha256']==sha(src)
    table=json.loads(args.data.read_bytes())
    data=json.loads((here/'templates61.json').read_bytes())
    old=json.loads((records/'inverses61.json').read_bytes())
    assert old['certificate_file']==sha(here/'templates61.json')
    assert len(table)==314 and len(data)==61
    deps=[src,obj,args.data,here/'schur_rows.py',here/'compact_units.py',
          here/'emit_rows.py',here/'templates61.json',records/'inverses61.json']
    report={'scope':'Literal products only. The matrix identities with the actual seed are separate.',
            'inputs':{f.name:sha(f) for f in deps},'checks':{}}
    for k in args.keys:
        for i,t,H,X,Y,S in inputs(k,decode(data[k]),old['results'][k]):
            name=f'Product{k}_{i}_{t}'
            assert table[name]==dict(u=len(H),v=len(X),w=X.shape[1],H=digest(H),X=digest(X),Y=digest(Y),S=digest(S))
            source,olean,log,ok,ker=(args.work/(name+'.'+ext) for ext in ('lean','olean','log','ok','kernel'))
            if args.partial and not ok.is_file():continue
            from product_windows import identify
            length=identify(source.read_text(),render(name,H,X,Y))
            details={}
            if length is not None:
                entry=json.loads((records/'checked.json').read_text())['modules']['ProductWindow']
                assert entry['leanchecker']
                assert entry['source_sha256']==sha(project/'integration'/'ProductWindow.lean')
                assert entry['olean_sha256']==sha(args.work/'ProductWindow.olean')
                details=dict(interval_limit=length,interval_source=entry['source_sha256'],
                             interval_object=entry['olean_sha256'],generator=sha(here/'product_windows.py'))
            assert ok.read_text()==''.join(sha(f)+'  '+f.name+'\n' for f in (source,olean,log))
            assert ker.is_file()
            sp.run([sys.executable,'-B',project/'audit.py',source,log],check=True,stdout=sp.DEVNULL)
            report['checks'][name]=dict(source=sha(source),olean=sha(olean),axioms=sha(log),leanchecker=True,**details)
    report['pending']=[k for k in table if k not in report['checks']]
    write(args.output,json.dumps(report,indent=2)+'\n')
    print(len(report['checks']),'of',len(table),'products matched including build receipts')
if __name__=='__main__':main()
