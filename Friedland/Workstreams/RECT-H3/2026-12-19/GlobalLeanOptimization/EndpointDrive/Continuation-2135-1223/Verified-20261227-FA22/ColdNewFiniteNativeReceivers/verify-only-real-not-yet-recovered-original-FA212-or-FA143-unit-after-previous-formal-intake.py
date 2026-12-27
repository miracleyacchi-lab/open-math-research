from pathlib import Path as P
import sys,hashlib,tarfile,json,re,time,fcntl,subprocess as S,shutil
h=P(__file__).resolve().parent;rank=int(sys.argv[1]);m=sys.argv[2];assert rank in (212,143);g=next(h.glob(f'fa{rank}-genuine-actual-positive-*'));r=json.loads((g/'pinned-replay-plan.json').read_bytes());ls=r['records'];i=next(i for i,a in enumerate(ls)if a['mod']==m);H=lambda b:hashlib.sha256(b).hexdigest();cache=h/'remote-readback';logical=f'H3-FA{rank}-Actual-Source-Object-Original-Physical-Stage-';returnname=lambda x:logical+x+'-Dec27.tar.xz';q=h.parent/'h3-recovery-1227/u5-port-join/source38/PaperPackage38';assert H((q/(m+'.lean')).read_bytes())==ls[i]['src'];enabled=g/'confirmed-current-root-and-no-existing-external-raw.json';assert enabled.is_file(),'wait until prior official adoption, current G/W true, and external original object evidence inspected';gate=json.loads(enabled.read_bytes());assert gate['rank']==rank and gate['checked_external_before_replay'] is True;parent=P(gate['adopted_origin_source']);sha=gate['adopted_origin_source_sha256'];assert H(parent.read_bytes())==sha;pp=P(gate['adopted_origin_physical']).read_text().strip().split(':');praw=next(P(k)/(parent.stem+'.olean') for k in pp if (P(k)/(parent.stem+'.olean')).is_file());assert H(praw.read_bytes())==gate['adopted_root_sha256'];assert gate['point_scope_confirmed']==r['scope_genuine_hashes'];assert '15,15,122' in re.sub(r'\s+','',parent.read_text()) and (rank!=143 or '19,21,212' in re.sub(r'\s+','',parent.read_text()))
assert not (g/'external-original-source-or-objects-offered-pause-and-inspect').exists()
if i:
 prv=ls[i-1]['mod'];arc=cache/returnname(prv);assert arc.is_file(),'previous accepted not yet available from remote archive'
 with tarfile.open(arc)as t:
  rec=json.loads(t.extractfile('actual-checked-logs/'+prv+'.accepted').read());assert rec==json.loads((g/'logs'/(prv+'.accepted')).read_bytes()) and rec['src']==ls[i-1]['src'] and all(j['exit']==0 for j in rec['checks'].values());assert H(t.extractfile('objects/'+prv+'.olean').read())==rec['raw']==H((g/'objects'/(prv+'.olean')).read_bytes())
 for _ in range(10):time.sleep(3)
assert not (g/'external-original-source-or-objects-offered-pause-and-inspect').exists();old=g/'logs'/(m+'.accepted');assert shutil.disk_usage(g).free>=845*1024**2,'leave 800MiB floor and pause before disk pressure'
if old.exists():
 chk=json.loads(old.read_bytes());assert H((g/'objects'/(m+'.olean')).read_bytes())==chk['raw'] and all(p['exit']==0 for p in chk['checks'].values())
else:
 assert not(g/'objects'/(m+'.olean')).exists() and not list((g/'logs').glob(m+'.*')),'never repeat failed or pending exact source';S.run([sys.executable,str(g/'check-only-a-new-authentic-source.py'),m],check=True)
print(old.read_text())
