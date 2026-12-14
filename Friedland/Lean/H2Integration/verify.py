"""Run from a Lean 4.33.1 environment with the pinned Mathlib on LEAN_PATH."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess as sub, sys
from assemble import ROOT

def sha(data): return hashlib.sha256(data).hexdigest()
def run(args,**kw): return sub.run(args,check=True,**kw)
def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('target', choices=['rect','square','frontier','flat','all','emit','one','accounts','reuse','combined','grid','plan','table','pair','reverse'])
    pa.add_argument('--build', type=Path, default=ROOT/'.h2-build')
    pa.add_argument('--kernel',action='store_true',help='recheck every module with leanchecker')
    args=pa.parse_args()
    work=args.build.resolve()
    work.mkdir(parents=True,exist_ok=True)
    for folder in ('base','current','integration'):
        for f in (ROOT/folder).glob('*.lean'):
            (work/f.name).write_bytes(f.read_bytes())
    run([sys.executable,'-B',str(ROOT/'assemble.py'),str(work)])
    if args.target in ('emit','grid','reuse','combined','plan','all','table','pair'):
        from legacy import prepare
        prepare(work)
    if args.target=='emit': return
    if args.target=='plan':
        seen=set()
        def scan(m):
            if m in seen or m.startswith(('Mathlib','Lean.','Std.')):return
            seen.add(m)
            text=(work/(m+'.lean')).read_text()
            for c in re.findall(r'^import ([\w.]+)',text,re.M):scan(c)
        for m in ('RectExact','ReverseRegion','SquareAll','FriedlandH2'):
            seen.clear()
            scan(m)
            print(m, len(seen), 'source modules',sum((work/(i+'.lean')).stat().st_size for i in seen),'bytes')
        return
    version=sub.check_output(['lean','--version'],text=True)
    print(version.strip(),flush=True)
    if 'version 4.33.1,' not in version: raise SystemExit('Expected Lean 4.33.1')
    paths=[str(Path(p).resolve()) for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
    os.environ['LEAN_PATH']=os.pathsep.join([str(work)]+paths)
    os.environ['LEAN_NUM_THREADS']='1'
    os.environ.setdefault('MIMALLOC_PURGE_DELAY','0')
    flags=['-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
    envkey=version+repr(flags)+repr(paths)
    visited={}
    def build(name):
        if name in visited:return visited[name]
        f=work/(name+'.lean')
        text=f.read_text()
        deps=re.findall(r'^import (\w[\w.]*)',text,re.M)
        child=[build(i) for i in deps if not i.startswith(('Mathlib','Lean.','Std.'))]
        key=sha((envkey+text+repr(child)).encode())
        tag=work/(name+'.digest')
        log=work/(name+'.output')
        obj=work/(name+'.olean')
        if not (obj.exists() and log.exists() and tag.exists() and
                tag.read_text()==key+' '+sha(obj.read_bytes())+' '+sha(log.read_bytes())):
            print('Lean',name,flush=True)
            tag.unlink(missing_ok=True)
            with log.open('w') as fd:
                run(['lean',*flags,'-o',obj.name,f.name],cwd=work,stdout=fd,stderr=sub.STDOUT)
            tag.write_text(key+' '+sha(obj.read_bytes())+' '+sha(log.read_bytes()))
        if re.search(r'^#print axioms ',text,re.M):
            run([sys.executable,'-B',str(ROOT/'audit.py'),str(f),str(log)])
        if args.kernel or name in ends:
            ck=work/(name+'.kernel-ok')
            if not ck.exists() or ck.read_text()!=tag.read_text():
                print('Kernel',name,flush=True)
                run(['leanchecker',name],cwd=work)
                ck.write_text(tag.read_text())
        visited[name]=key
        return key
    groups={'pair':['FriedlandH2'],'reverse':['ReverseRegion'],'combined':['SquareAll'],'table':['LegacyTable'],'reuse':['Legacy66'],
            'grid':['Grid7','Grid9','Grid11'],'one':['RectAll'],'accounts':['Accounting','JoinedReceivers'],'rect':['RectExact'],'square':['SquareFrontier','JoinedReceivers'],
            'frontier':['RectFrontier'],'flat':['Exactsq','Exactrc','Coverage','Receivers','FourierRepair']}
    ends=groups[args.target] if args.target!='all' else groups['reverse']+groups['combined']
    for name in ends:build(name)
    print('Verified',ends,'via',len(visited),'modules. Read theorem types for remaining hypotheses.')
if __name__=='__main__':main()
