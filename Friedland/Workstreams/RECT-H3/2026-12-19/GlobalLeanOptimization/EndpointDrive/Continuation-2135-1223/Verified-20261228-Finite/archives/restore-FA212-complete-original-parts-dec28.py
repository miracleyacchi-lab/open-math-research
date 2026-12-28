#!/usr/bin/env python3
"""Restore the 20 verified original FA212 stages into a NEW directory.
Needs Python 3.11+, HTTPS access unless --cache contains each completed archive. For
optional verification provide an already-restored Lean 4.33.1/Mathlib physical parent path;
no historical row proof is regenerated. Never writes to an old environment.
"""
from pathlib import Path as P, PurePosixPath
import argparse,urllib.request,hashlib,tarfile,io,json,os,shutil,re,subprocess as S,sys
G='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research'
DEFAULT=G+'/138a09e77242eee58c22147ade34ba729801e70f/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/Verified-20261228-Finite/archives/FA212-All-20-Actual-Git-Binaries-Plus-Library.json'
def sha(data):return hashlib.sha256(data).hexdigest()
def read(url,n): 
 if not url.startswith(G+'/'):raise ValueError('unexpected repository')
 with urllib.request.urlopen(url,timeout=60)as response:b=response.read(n+1)
 if len(b)>n:raise ValueError('too much data')
 return b
def require(e,msg):
 if not e:raise ValueError(msg)
a=argparse.ArgumentParser(description=__doc__);a.add_argument('--index',type=P);a.add_argument('--dest',type=P,required=True);a.add_argument('--cache',type=P);a.add_argument('--bin',type=P);a.add_argument('--upstream-path',type=P);a.add_argument('--reserve-mib',type=int,default=800);a.add_argument('--verify-stage-archives-only',action='store_true');args=a.parse_args()
require(bool(args.bin)==bool(args.upstream_path),'--bin and --upstream-path must be supplied together')
j=json.loads(args.index.read_bytes()if args.index else read(DEFAULT,250000));d=j['original_archives'];require(len(d)==20 and j['root_grid']=='RectangularH3.GridSpan 19 21 43 212','wrong index');require(not args.dest.exists(),'target already exists');parent=args.dest.parent.resolve(strict=True)
need=(30 if args.verify_stage_archives_only else 290)*1048576;require(shutil.disk_usage(parent).free>need+1048576*max(args.reserve_mib,0),'insufficient space for new restore and reserve')
args.dest.mkdir();tgt=args.dest.resolve();out=tgt/'objects';out.mkdir();sources=tgt/'source';sources.mkdir();ev=tgt/'audit';ev.mkdir();records={}
for mod,v in d.items():
 require(re.fullmatch(r'[A-Za-z0-9]+',mod)and all(re.fullmatch(r'[A-Za-z0-9-]+\.tar\.xz',v['archive'])for _ in [0]),'unsafe name')
 cached=(args.cache/v['archive'])if args.cache else None
 if cached and cached.is_file():
  require(cached.stat().st_size==v['bytes'],'invalid cache');blob=cached.read_bytes()
 else:
  parts=[]
  for item in v['actual_git_binary_components']:
   name=PurePosixPath(item['path']);require(not name.is_absolute()and '..'not in name.parts and re.fullmatch('[a-f0-9]{40}',v['git_binary_commit']),'unsafe Git path/ref');bb=read(G+'/'+v['git_binary_commit']+'/'+str(name),item['bytes']);require(len(bb)==item['bytes']and sha(bb)==item['sha256'],'part SHA mismatch');parts.append(bb)
  blob=b''.join(parts)
 require(len(blob)==v['bytes']and sha(blob)==v['sha256'],'whole archive SHA mismatch');z=tarfile.open(fileobj=io.BytesIO(blob));names=z.getnames();require(len(names)==len(set(names))and all(x.isfile()and 0<=x.size<150*1048576 and not PurePosixPath(x.name).is_absolute()and '..'not in PurePosixPath(x.name).parts for x in z),'invalid tar');sums=dict((n,h)for h,n in(x.split('  ',1)for x in z.extractfile('SHA256SUMS').read().decode().splitlines()));require(set(sums)==set(names)-{'SHA256SUMS'},'wrong member list')
 for n,h in sums.items():
  fp=z.extractfile(n);h0=hashlib.file_digest(fp,'sha256').hexdigest();require(h0==h,'invalid '+n)
 logs=f'actual-checked-logs/{mod}.accepted';receipt=json.loads(z.extractfile(logs).read());require(receipt['raw']==sums['objects/'+mod+'.olean']and receipt['src']==sums['source/'+mod+'.lean'],'declared object/source mismatch');records[mod]={'archive_sha':v['sha256'],'src':receipt['src'],'raw':receipt['raw'],'members':len(names)}
 if not args.verify_stage_archives_only:
  for n in [n for n in sums if n=='objects/'+mod+'.olean'and mod!='FASolved19' or n=='source/'+mod+'.lean' or n.startswith('audit/')]:
   dest=(out if n.startswith('objects/')else sources if n.startswith('source/')else ev)/PurePosixPath(n).name
   with dest.open('xb')as f:shutil.copyfileobj(z.extractfile(n),f)
 first=next(k for k in sums if k.endswith('pinned-replay-plan.json'));plan=json.loads(z.extractfile(first).read())
 print(mod,receipt['raw'],len(names),flush=True)
(tgt/'restored.json').write_text(json.dumps(records,indent=2)+'\n')
if not args.bin:sys.exit()
require(not args.verify_stage_archives_only,'cannot compile when only auditing archive checksums');up=args.upstream_path.read_text().strip().split(os.pathsep);fast=next((P(q)/'Fast267.olean' for q in up if(P(q)/'Fast267.olean').is_file()),None);require(fast is not None and hashlib.file_digest(fast.open('rb'),'sha256').hexdigest()==plan['do_not_recompute_Fast267'],'wrong/missing Fast267 original')
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),*up]));lean=str((args.bin/'lean').resolve());check=str((args.bin/'leanchecker').resolve());require('4.33.1'in S.check_output([lean,'--version'],text=True),'wrong Lean');mod='FASolved19';ol=out/(mod+'.olean');audit=ev/next(r['standard_audit']for r in plan['records']if r['mod']==mod)
for tag,cmd in [('strict',[lean,'-j1','-M5700','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-o',str(ol),mod+'.lean']),('type-std3',[lean,'-j1','-DwarningAsError=true','-Ddebug.skipKernelTC=false',str(audit)]),('independent-K',[check,'-v',mod])]:
 q=S.run(cmd,cwd=sources,env=env,stdout=S.PIPE,stderr=S.STDOUT,timeout=480);(tgt/(tag+'.log')).write_bytes(q.stdout);require(q.returncode==0 and sha(ol.read_bytes())==records[mod]['raw']and b'sorryAx'not in q.stdout,tag+' failed')
 if tag=='type-std3': require({u.strip()for s in re.findall(r'depends on axioms:\s*\[([^\]]+)\]',q.stdout.decode())for u in s.split(',')}=={'propext','Classical.choice','Quot.sound'},'axiom mismatch')
 if tag=='independent-K':require(b'replaying FASolved19' in q.stdout,'no terminal replay')
print('FA212 terminal strict / exact type / independent K: PASS on separate restored native objects, not a full offline toolchain rebuild')
