"""Check the four candidate blobs against the exact upstream toolchain.

Run from this research branch. Pass a checkout of lefttosolve2/open-math-agents
and set OMA_FC to a local, prepared formal-conjectures checkout. See README.
The check.sh script writes its staged libraries in OMA_FC.
"""
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
def blob(p):
 data=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def require(ok,why):
 if not ok: raise SystemExit(why)
def check():
 args=argparse.ArgumentParser(description=__doc__)
 args.add_argument('checkout',nargs='?',type=Path)
 args.add_argument('--lean',action='store_true')
 args.add_argument('--isolated',action='store_true',help='Replay literal H2 definitions, proof bodies and statement guards using Lean in LEAN_PATH')
 args.add_argument('--kernel',action='store_true',help='Also run leanchecker on all six definition-only modules in the isolated run')
 opts=args.parse_args()
 if opts.kernel: opts.isolated=True
 doc=json.loads((base/'evidence'/'manifest.json').read_text())
 for p,sha in doc['submission'].items():
  require(blob(base/p)==sha,'Source hash mismatch: '+p)
  require((base/p).stat().st_size<=512*1024,'Size: '+p)
  print('SOURCE_OK',p)
  n=doc['key'][p]
  entry=json.loads((base/'evidence'/(n+'.lint.json')).read_text())
  require(entry['file']==p and entry['ok'] and not entry['errors'],'Static lint: '+p)
  dep=json.loads((base/'evidence'/(n+'.merged.json')).read_text())
  require(dep['ok'] and dep['checked'] and not dep['errors'],'Dependency lint: '+p)
  print('RECORDED_LINT_OK',n,len(dep['checked']))
  module='BothReductions' if n.endswith('reductions') else 'Flat'+n[:2]
  d=base.parent/'current'
  require((base/p).read_text().split('import Mathlib\n',1)[1] in (d/(module+'.lean')).read_text(),'Isolated body differs: '+p)
  if opts.checkout and n.endswith('reductions'):
   parent=(opts.checkout/entry['prerequisite']).read_text()
   ns=entry['target'].removesuffix('.H2')
   frag=(d/'UpBoth.lean').read_text().split('namespace '+ns+'\n',1)[1].split('\nend '+ns,1)[0].strip()
   head='def H2 : Prop :='
   require(frag.startswith(head) and parent.count(head)==1,'Ambiguous parent: '+p)
   body,sep,_=parent.split(head,1)[1].partition('\n\n')
   require(bool(sep) and body.strip()==frag[len(head):].strip(),'Different complete H2 body: '+p)
   print('TARGET_MATCH',ns+'.H2',hashlib.sha256(body.strip().encode()).hexdigest())
   guard=(opts.checkout/'tools/oma_guard.lean').read_text().removeprefix('import Lean\n').strip()
   require(guard in (d/'BothReductions.lean').read_text(),'Different guard')
 if opts.isolated:
  with tempfile.TemporaryDirectory() as tmp:
   stage=Path(tmp)
   env=dict(os.environ)
   deps=[str(Path(i).absolute()) for i in env.get('LEAN_PATH','').split(os.pathsep) if i]
   env['LEAN_PATH']=os.pathsep.join([str(stage)]+deps)
   require('4.33.1' in subprocess.check_output(['lean','--version'],text=True),'Lean 4.33.1 required')
   for module in ['UpBoth','BothReductions','Flatsq','Flatrc','Exactsq','Exactrc']:
    fn=module+'.lean'
    shutil.copy(d/fn,stage/fn)
    proc=subprocess.run(['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-o',module+'.olean',fn],text=True,capture_output=True,cwd=stage,env=env)
    print(proc.stdout,proc.stderr,flush=True)
    proc.check_returncode()
    require(proc.stdout.count('OMA guard: ok')=={'UpBoth':0,'BothReductions':2,'Exactsq':0,'Exactrc':0}.get(module,1),'Guard did not run')
    if module!='UpBoth':
     (stage/'report').write_text(proc.stdout)
     subprocess.run([sys.executable,str(base.parent/'audit.py'),fn,'report'],cwd=stage,check=True)
   print('ISOLATED_OK (definition-only parent imports)',flush=True)
   if opts.kernel:
    for module in ['UpBoth','BothReductions','Flatsq','Flatrc','Exactsq','Exactrc']:
     subprocess.run(['leanchecker',module],cwd=stage,env=env,check=True)
     print('REPLAY_OK',module,flush=True)
 if not opts.checkout:
  require(not opts.lean,'Provide an upstream checkout to run the upstream checker')
  return
 upstream=opts.checkout.resolve()
 env=os.environ.copy()
 if opts.lean:
  require('OMA_FC' in env,'Set OMA_FC to an absolute path')
  fc=Path(env['OMA_FC']).resolve()
  require(subprocess.check_output(['git','-C',fc,'rev-parse','HEAD'],text=True).strip()==doc['formal_conjectures'],'Wrong formal-conjectures commit')
  env['OMA_FC']=str(fc)
  env['OMA_LINT_MERGED']='1'
  env.setdefault('LEAN_NUM_THREADS','1')
 with tempfile.TemporaryDirectory() as d:
  stage=Path(d)
  for f,sha in doc['official_inputs'].items():
   src=upstream/f
   require(blob(src)==sha,'Upstream input changed. Re-evaluate before using: '+f)
   (stage/f).parent.mkdir(exist_ok=True,parents=True)
   shutil.copyfile(src,stage/f)
  for p,sha in doc['submission'].items():
   if (upstream/p).is_file():
    require(blob(upstream/p)==sha,'Occupied by a different contribution: '+p)
   (stage/p).parent.mkdir(exist_ok=True,parents=True)
   shutil.copyfile(base/p,stage/p)
  for p in sorted(doc['submission'],key=lambda s: (not s.startswith('reductions/'),s)):
   cmd=['bash','tools/check.sh',p,'verdict.json']
   if not opts.lean:cmd.append('--batch-lint-only')
   r=subprocess.run(cmd,cwd=stage,env=env)
   v=json.loads((stage/'verdict.json').read_text())
   print(json.dumps(v,ensure_ascii=False),flush=True)
   require(r.returncode==0 and v['ok'] and not v['errors'] and (not opts.lean or v.get('verdict')=='accepted'),'Rejected or fault: '+p)
   require(v.get('prerequisite') in doc['submission'] or v.get('prerequisite') in doc['official_inputs'],'Unknown dependency: '+p)
if __name__=='__main__':check()
