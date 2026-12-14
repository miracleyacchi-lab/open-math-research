"""Reconstruct each kernel page from the cached templates and compare its
raw checks and its exact alignment and inverse parents with their receipts.
"""
from pathlib import Path
import argparse,subprocess as sp,sys,json
from replay_rows import sha,here,project,records,write

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser()
    ap.add_argument('work',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--partial',action='store_true')
    args=ap.parse_args()
    work=args.work.resolve()
    sp.run([sys.executable,'-B',here/'scatter_rows.py',work],check=True)
    index=json.loads((work/'Scatter.json').read_bytes())
    aligned=json.loads((records/'marked61.json').read_bytes())
    nums=json.loads((records/'numeric61.json').read_bytes())
    modules=json.loads((records/'checked.json').read_bytes())['modules']
    deps=[here/'scatter_rows.py',here/'templates61.json',here/'core61.json',work/'Scatter.json']
    for name in ('RectRows','MarkCell','JumpKernel','NumericRows'):
        source=project/'integration'/(name+'.lean')
        obj=work/(name+'.olean')
        assert modules[name]['leanchecker'] and sha(source)==modules[name]['source_sha256']
        assert sha(obj)==modules[name]['olean_sha256']
        deps.extend([source,obj])
    report={'scope':'Free-coordinate evaluations and pivot products only, not the final rank.',
        'inputs':{f.name:sha(f) for f in deps},'pages':{},'blocks':0,'cells':0}
    for name,t in index.items():
        src,obj,log,ok,ker=(work/(name+'.'+s) for s in ('lean','olean','log','ok','kernel'))
        if args.partial and not ok.exists():continue
        h={}
        for prefix,key,data in (('','parent',nums),('Align','alignment',aligned)):
            tag=prefix+t['base']
            m=data['pages'][tag]
            assert m['source']==t[key]==sha(work/(tag+'.lean'))
            assert m['olean']==sha(work/(tag+'.olean'))
            h[tag]=m['olean']
        assert t['source']==sha(src) and ker.is_file()
        assert ok.read_text()==''.join(sha(f)+'  '+f.name+'\n' for f in (src,obj,log))
        assert src.read_text().count('#print axioms ')==4*t['blocks']
        sp.run([sys.executable,'-B',project/'audit.py',src,log],check=True,stdout=sp.DEVNULL)
        report['pages'][name]=dict(source=t['source'],olean=sha(obj),axioms=sha(log),leanchecker=True,
            blocks=t['blocks'],cells=t['cells'],parents=h)
        report['blocks']+=t['blocks']
        report['cells']+=t['cells']
    if not args.partial:assert (report['blocks'],report['cells'])==(851,337561)
    report['pending']=[k for k in index if k not in report['pages']]
    write(args.report,json.dumps(report,indent=2)+'\n')
    print('Checked',report['blocks'],'of 851 marked kernel blocks and',report['cells'],'of 337561 free entries')
if __name__=='__main__':main()
