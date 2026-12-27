from pathlib import Path as P
import json,hashlib,tarfile,io,os
d=P(__file__).parent;p=d.parent;s=p/'selected';sha=lambda b:hashlib.sha256(b).hexdigest()
rec=d/'original-owner-hyperplane-rank-coercion-R2-consumer-source-SHAs-and-first-ordinary-diagnostic.json'
r=json.loads(rec.read_bytes());orig=r['failed_source'];old=p/'future-ordinary-units'/orig
files={'source-revisions-original-SHAs.json':rec.read_bytes(),'original-strict.log':(old/'strict.log').read_bytes(),'original-strict.time':(old/'strict.time').read_bytes(),'generator.py':(d/'fix_only_the_measured_universe_of_the_owner_sup_and_the_explicit_bottom_scalar_on_every_real_dependency_of_the_6117_rank_bridge.py').read_bytes(),'assemble-and-check.py':P(__file__).read_bytes(),'failed-source/'+orig+'.lean':(s/(orig+'.lean')).read_bytes()}
for n,h in r['new_sources'].items():
 b=(s/(n+'.lean')).read_bytes();assert sha(b)==h;files['revised-source/'+n+'.lean']=b
assert sha(files['original-strict.log'])==r['actual_measured_error_SHA']
files['scope-and-recovery.txt']=b"The eight source candidates explicitly type each outer supremum as Submodule, specifying the scalar of mem_bot. No mathematical claim accepted by this differential. The first original candidate failed ordinary type elaboration (3.090s); this is not a mathematical counterexample. Keep same V24 fixed physical positions, same owner spans, same simultaneous private weights and shared receiver. Restore only these sources beside parents, never overwrite. Frozen V24 paper 786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7; old source archive SHA256s 42d5675dbabc9690bb8594836a3ada0059ae6e05656720b36be3cb4856822de1, 18151aa41db586d6f4e5da27bb650bcfa4176626f0953d786ff11461b00f0b0d, 386467f5cbf4177f43ed1d3812854eaab4c35f7e41cccf1aff032bee0a997e19; verified no-private physical endpoint raw dbc88ee6cd0168f232c0ef896b26eea1d2c489c50fb324970338d3c3230d92cc.\n"
files['SHA256SUMS']=''.join(sha(b)+'  '+k+'\n'for k,b in sorted(files.items())).encode()
a=p/'H3-U2-True-Owner-Sum-and-All-Actual-Private-Receiver-Hyperplane-Rank-Source-Revisions-R2-on-Measured-Ordinary-Type-Diagnostic-Dec27.tar.xz'
if not a.exists():
 with tarfile.open(a,'x:xz')as t:
  for k,b in sorted(files.items()):z=tarfile.TarInfo(k);z.size=len(b);t.addfile(z,io.BytesIO(b))
with tarfile.open(a)as t:assert t.getnames()==sorted(files) and all(t.extractfile(k).read()==v for k,v in files.items())
g=p/'git-true-6117-original-unrounded-rank-outer-submodule-R2-and-first-measured-type-diagnostic';g.mkdir(exist_ok=True)
for k,b in files.items():
 x=g/k;x.parent.mkdir(exist_ok=True,parents=True)
 if x.exists():assert x.read_bytes()==b
 else:x.write_bytes(b)
if not(g/a.name).exists():os.link(a,g/a.name)
print(sha(a.read_bytes()),a.stat().st_size,len(files))
