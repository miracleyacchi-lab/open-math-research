#!/usr/bin/env python3
"""Root dispatcher only; require the two exact aggregate K receipts before the classifier."""
from pathlib import Path
import hashlib, json, os
R=Path.cwd().resolve(); D=R/'h3-scope-1521/agg-387'; N=R/'h3-387-1521/native'; Q=R/'h3-dispatch-1521/inbox'
def check(n,log):
 t=json.loads((D/n/'ticket.json').read_text())
 f=D/log
 k=f.with_suffix('.native-k.json')
 a=json.loads(k.read_text())
 assert a['status']=='accepted-native-K-only' and a['module']==n
 assert a['object_sha256']==t['object_sha256']
 assert a['closure_manifest_sha256']==t['closure_manifest_sha256']
 assert a['log_sha256']==hashlib.sha256(f.read_bytes()).hexdigest()
 return t
L='ThirdFiniteAllocationGridLatestRestoredNext'; S='ThirdFiniteAllocationGridResidualNext'
check(L,'LatestRestored.native-k.log'); residual=check(S,'Residual.native-k.log')
m='ThirdHistoricalNegative387Next'; src=N/(m+'.lean')
t={'stage':str(N),'module':m,'lane':'early','priority':-180,
 'deps':[],'lean_path':str(N)+':'+residual['lean_path'],'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest()}
dst=Q/f'early-{m}-native-1521.json'
assert not dst.exists()
tmp=dst.with_suffix('.tmp')
tmp.write_text(json.dumps(t)+'\n'); os.replace(tmp,dst)
