#!/usr/bin/env python3
"""One independently replayed unchanged object under the selected nonexact closure.
The root dispatcher alone invokes this worker; it shares the original resource guard.
A successful result is K-only, never a new strict/source acceptance receipt.
"""
import csv, hashlib, json, os, pathlib, re, subprocess, time, sys
R=pathlib.Path.cwd().resolve(); D=R/'h3-scope-1521'
guard=R/'h3-publish-0330/Operations/process_metrics.py'
B=R/'h3-toolchain-0330/lean-4.33.1-linux/bin'
stderr=sys.stderr

def under(p):
 p=pathlib.Path(p).resolve(); assert p.is_relative_to(R); return p
def digest(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def name(n):
 assert re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',n) and '..' not in n
 return pathlib.Path(*n.split('.')).with_suffix('.olean')
def read_manifest(p):
 with p.open() as f:r=list(csv.DictReader(f,delimiter='\t'))
 assert len(r)==len({i['module'] for i in r})
 return {i['module']:i for i in r}
def run(ticket,log):
 x=json.loads(under(ticket).read_text()); assert x['mode']=='native-K-only'
 m=x['module']; assert m in x['listed_changed_cone']
 manifest=under(x['closure_manifest']); assert digest(manifest)==x['closure_manifest_sha256']
 rows=read_manifest(manifest)
 paths=[under(p) for p in x['lean_path'].split(':')]
 assert len(paths)==len(set(paths)) and all(p.is_dir() for p in paths)
 out=under(log); assert not out.exists(),out
 targets=[under(p) for p in x.get('prior_k_only_receipts',[])]
 assert not targets, 'phase runner verifies sequencing before dispatch'
 reachable=set()
 def walk(n):
  if n in reachable:return
  reachable.add(n)
  rr=rows[n]
  assert rr['header_source'] in ('historical binary header','captured binary header','standard boundary'), (n,rr['header_source'])
  for y in filter(None,rr['immediate_imports'].split(',')):walk(y)
 walk(m)
 for n in reachable:
  r=rows[n]; rel=name(n)
  p=next((v/rel for v in paths if (v/rel).is_file()),None)
  assert p is not None and digest(p)==r['object_sha256'],(n,p)
 assert rows[m]['object_sha256']==x['object_sha256'],m
 # The preflight compares bytes of every reachable first match, then the only validation starts below.
 meta={'module':m,'status':'pending','object_sha256':x['object_sha256'],'closure_manifest_sha256':x['closure_manifest_sha256'],'reachable':len(reachable),'mode':'native-K-only'}
 script=r"""set -euo pipefail
exec 9>>"$H3_LEAN_SHARED_LOCK"
flock -E 75 -w 120 9
awk '/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}' /proc/meminfo
printf 'entered\t%s\n' "$(date +%s.%N)"
trap 'printf "left\t%s\n" "$(date +%s.%N)"' EXIT
python3 "$1" timeout 17 "$2/leanchecker" -v "$3"
"""
 env={**os.environ,'LEAN_PATH':':'.join(str(p) for p in paths),'H3_LEAN_SHARED_LOCK':str(R/'h3-toolchain-0330/h3-lean.lock'),'PATH':str(B)+os.pathsep+os.environ.get('PATH','')}
 meta['queued_ns']=time.time_ns()
 with out.open('x') as f:
  result=subprocess.run(['bash','-c',script,'native-K-only',str(guard),str(B),m],env=env,stdout=f,stderr=subprocess.STDOUT)
 meta['finished_ns']=time.time_ns()
 ll=out.read_text()
 meta['log_sha256']=digest(out)
 meta['returncode']=result.returncode
 meta['status']='accepted-native-K-only' if result.returncode==0 and f'replaying {m}' in ll else 'not-accepted-native-K-only'
 f=out.with_suffix('.native-k.json'); assert not f.exists()
 f.write_text(json.dumps(meta,sort_keys=True)+'\n')
 return result.returncode if result.returncode else int(meta['status']!='accepted-native-K-only')
if __name__=='__main__':
 assert len(sys.argv)==3
 raise SystemExit(run(sys.argv[1],sys.argv[2]))
