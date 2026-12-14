"""Run upstream tools/check.sh on rectangular drafts, preserving independent results.

The route manifest only supplies the file tree. A static verdict never qualifies
as an accepted full run. No files are submitted to a server.
"""
import argparse,json,os,subprocess,tempfile,shutil
from pathlib import Path
from assemble_parent import BASE,HERE,sha,blob,TARGET

def key(inputs):
    return sha(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode())

def prepare(up,source,work):
    ref=json.loads((BASE/'partial/evidence/manifest.json').read_bytes())
    evidence=json.loads((source/'route.json').read_bytes())
    if evidence['upstream']!=ref['upstream'] or evidence['root']!=TARGET:
        raise ValueError('Unrelated route')
    for f,h in ref['official_inputs'].items():
        data=(up/f).read_bytes()
        if blob(data)!=h:raise ValueError('Changed official input '+f)
        (work/f).parent.mkdir(exist_ok=True,parents=True)
        (work/f).write_bytes(data)
    extra='tools/large_proofs.txt'
    if (up/extra).is_file():shutil.copyfile(up/extra,work/extra)
    (work/'proofs').mkdir(exist_ok=True)
    files=evidence['files']
    chains={}
    roots=[]
    for f,info in files.items():
        if not f.startswith(('reductions/'+TARGET+'.R','proofs/'+TARGET+'.R')) or '/' in f.split('/',1)[1]:
            raise ValueError(f)
        data=(source/f).read_bytes()
        if sha(data)!=info['sha256'] or len(data)!=info['bytes']:raise ValueError('Changed draft '+f)
        prev=info['parent']
        if prev is None:roots.append(f)
        elif prev not in chains:raise ValueError('Expected parent first '+f)
        chain=sha((chains.get(prev,ref['upstream'])+sha(data)).encode())
        if chain!=info['chain']:raise ValueError('Changed chain '+f)
        chains[f]=chain
    if roots!=['reductions/'+TARGET+'.R2.lean']:raise ValueError(roots)
    if evidence!=json.loads((HERE/'route.json').read_bytes()):raise ValueError('Unregistered tree')
    return ref,files

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('upstream',type=Path)
    ap.add_argument('source',type=Path)
    ap.add_argument('receipts',type=Path)
    ap.add_argument('--prepare-only',action='store_true')
    args=ap.parse_args()
    out=args.receipts.resolve()
    with tempfile.TemporaryDirectory() as td:
        wd=Path(td)
        ref,files=prepare(args.upstream,args.source,wd)
        if args.prepare_only:
            print('Authenticated inputs only:',len(files))
            return
        out.mkdir(parents=True,exist_ok=True)
        fc=Path(os.environ['OMA_FC']).resolve()
        env=dict(os.environ,OMA_FC=str(fc),OMA_LINT_MERGED='1')
        version=subprocess.check_output(['lean','--version'],text=True,env=env,cwd=fc).strip()
        if ref['lean'].lstrip('v') not in version:raise ValueError(version)
        ext={n:sha((fc/n).read_bytes()) for n in ('lean-toolchain','lake-manifest.json')}
        accepted=set()
        for f,info in files.items():
            if info['parent'] and info['parent'] not in accepted:
                print('Blocked by parent',f,flush=True)
                continue
            b=(args.source/f).read_bytes()
            if sha(b)!=info['sha256']:raise ValueError(f)
            (wd/f).write_bytes(b)
            sig=key(dict(official=ref['official_inputs'],pin=ref['upstream'],chain=info['chain'],
                         lean=version,manifest=ext,mode='tools/check.sh full'))
            receipt=out/(sig+'.json')
            if receipt.exists():
                prev=json.loads(receipt.read_bytes())
                v=prev['result']
                if (prev.get('key')==sig and prev.get('status')==0 and prev.get('hash')==key(v)
                    and v.get('file')==f and v.get('verdict')=='accepted'):
                    print('Matched',f,flush=True)
                    accepted.add(f)
                    continue
            verdict=wd/'current.json'
            verdict.unlink(missing_ok=True)
            print('Checking',f,flush=True)
            proc=subprocess.run(['bash','tools/check.sh',f,verdict.name],env=env,cwd=wd)
            v=json.loads(verdict.read_bytes()) if verdict.exists() else {}
            data={'key':sig,'file':f,'status':proc.returncode,'result':v,'hash':key(v)}
            tmp=receipt.with_suffix('.tmp')
            tmp.write_text(json.dumps(data,indent=2)+'\n')
            tmp.replace(receipt)
            if proc.returncode==0 and v.get('file')==f and v.get('verdict')=='accepted':
                accepted.add(f)
            else:
                print(v.get('verdict'),v.get('reason'),flush=True)
        print(len(accepted),'accepted of',len(files))
        if accepted!=set(files):raise SystemExit(1)

if __name__=='__main__':main()
