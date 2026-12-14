"""Verify cached marked-cell checks, including their numeric parent and exact object hashes."""
from pathlib import Path
import json,sys,argparse,subprocess as sp
from replay_rows import sha,here,records,project,write

def main():
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    p.add_argument('--partial',action='store_true')
    p.add_argument('--report',required=True,type=Path)
    args=p.parse_args()
    work=args.work.resolve()
    sp.run([sys.executable,'-B',here/'align_blocks.py',work],check=True,stdout=sp.DEVNULL)
    cert=json.loads((records/'numeric61.json').read_text())
    prepared=json.loads((work/'Align.json').read_text())
    checked=json.loads((records/'checked.json').read_text())['modules']
    depends=[here/'align_blocks.py',here/'templates61.json',here/'core61.json',
             records/'numeric61.json',work/'Align.json']
    for key in ('MarkCell','JumpKernel','NumericRows'):
        assert checked[key]['leanchecker']
        src=project/'integration'/(key+'.lean')
        assert sha(src)==checked[key]['source_sha256']
        obj=work/(key+'.olean')
        assert sha(obj)==checked[key]['olean_sha256']
        depends.extend([src,obj])
    report={'scope':'literal indexed Mark.agree only; no assertion for unchecked pages or other seed equations',
            'inputs':{f.name:sha(f) for f in depends},'pages':{},'blocks':0,'cells':0}
    for name,(n,c,s,b) in prepared.items():
        base=name.removeprefix('Align')
        parent=cert['pages'][base]
        assert b==parent['source']==sha(work/(base+'.lean'))
        assert parent['olean']==sha(work/(base+'.olean'))
        src,obj,log,ok,ker=(work/(name+'.'+ext) for ext in ('lean','olean','log','ok','kernel'))
        if args.partial and not ok.exists():continue
        assert s==sha(src) and ker.is_file()
        assert ok.read_text()==''.join(sha(f)+'  '+f.name+'\n' for f in (src,obj,log))
        assert n==src.read_text().count('#print axioms ')
        sp.run([sys.executable,'-B',project/'audit.py',src,log],check=True,stdout=sp.DEVNULL)
        report['pages'][name]=dict(source=s,olean=sha(obj),axioms=sha(log),leanchecker=True,blocks=n,cells=c)
        report['blocks']+=n
        report['cells']+=c
    if not args.partial:assert (report['blocks'],report['cells'])==(851,237683)
    report['pending']=[k for k in prepared if k not in report['pages']]
    write(args.report,json.dumps(report,indent=2)+'\n')
    print('Certified equalities for',report['blocks'],'out of 851 selected diagonal blocks,',report['cells'],'entries.')
if __name__=='__main__':main()
