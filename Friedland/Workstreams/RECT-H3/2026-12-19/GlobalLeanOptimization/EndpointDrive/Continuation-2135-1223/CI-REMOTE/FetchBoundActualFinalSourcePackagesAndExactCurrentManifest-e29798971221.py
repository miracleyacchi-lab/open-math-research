"""Runtime source-only fetch for one explicitly bound final U4 job.
No Git writer, no proof; exact root marker and immutable source pins only.
"""
from pathlib import Path as P,PurePosixPath
import sys,json,hashlib,base64,io,tarfile,urllib.request,time,os,re
H=lambda b:hashlib.sha256(b).hexdigest();G=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
BASE='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'
BR='research/rect-h3-global-lean-plan-20261219'
MP='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'
def get(ref,path):
 assert all(not ''.__eq__(x) and x not in ('.','..')for x in PurePosixPath(path).parts)
 for t in range(3):
  try:
   with urllib.request.urlopen(urllib.request.Request(BASE+ref+'/'+path,headers={'User-Agent':'H3-final-approved-native-source-only','Cache-Control':'no-cache'}),timeout=90)as z:return z.read()
  except OSError:
   if t==2:raise
   time.sleep(t+1)
def unpack(raw,o):
 with tarfile.open(fileobj=io.BytesIO(raw))as z:
  d={};seen=set()
  for m in z:
   if m.isdir():continue
   x=PurePosixPath(m.name);assert m.isfile()and not x.is_absolute()and '..'not in x.parts and m.name not in seen
   seen.add(m.name);d[str(x).removeprefix('./')]=z.extractfile(m).read()
  assert 'SHA256SUMS'in d
  led={n:h for h,n in(l.split('  ',1)for l in d['SHA256SUMS'].decode().splitlines())};assert set(led)|{'SHA256SUMS'}==set(d)
  for n,h in led.items():assert H(d[n])==h
  o.mkdir()
  for n,b in d.items():p=o/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def main(rootSpecPath,rootSpecSHA,activation,out):
 assert re.fullmatch('[0-9a-f]{40}',activation)and activation==os.environ['GITHUB_SHA']and os.environ['GITHUB_REPOSITORY']=='miracleyacchi-lab/open-math-research'and os.environ['GITHUB_REF_NAME']==BR
 root=P(rootSpecPath);assert H(root.read_bytes())==rootSpecSHA;q=json.load(open(root));o=P(out);assert not o.exists();o.mkdir()
 raw=get(activation,q['marker_path']);assert H(raw)==q['marker_sha256'];(o/'actual-marker.txt').write_bytes(raw)
 for key,name in (('binding','root-binding.json'),('complete36_restore','complete36-restore.json'),('actual_cold_receipt','actual-latest-cold-receipt.json')):
  a=q['activation_files'][key];b=get(activation,a['path']);assert H(b)==a['sha256'];(o/name).write_bytes(b)
 b=json.load(open(o/'root-binding.json'));x=json.load(open(o/'complete36-restore.json'));assert b['actual_binding_marker_sha256']==q['marker_sha256']and x['actual_original_contiguous_prefix']==36 and x['actual_U4_selected_names_accepted']==16555 and x['root_verified_remote_and_separate_library_readback']
 immutable=get(q['root_approved_manifest_commit'],MP);live=get('refs/heads/'+BR,MP);a=json.loads(immutable);l=json.loads(live);assert H(immutable)==b['actual_approved_immutable_manifest_sha256'] and a['revision']==b['actual_approved_manifest_revision'] and l['revision']>=a['revision']
 for j in (a,l):
  r=j['current_work_root'];assert r['module']==b['actual_approved_latest_root_module']and r['sha256']==b['actual_approved_latest_root_sha256']and r['archive_sha256']==b['actual_approved_latest_root_archive_sha256']and 'U4'in j['remaining_nine_inputs']
 (o/'manifest-immutable.json').write_bytes(immutable);(o/'manifest-live-at-activation.json').write_bytes(live)
 for key,a in q['source_pins'].items():
  v=get(a['commit'],a['path']);assert G(v)==a['git_blob']and H(v)==a['transport_sha256']and len(v)==a['transport_bytes']
  if key=='last_publisher':
   (o/a['path'].split('/')[-1]).write_bytes(v);continue
  raw=base64.b64decode(v,validate=True) if a['encoding']=='base64text'else v
  assert len(raw)==a['archive_bytes']and H(raw)==a['archive_sha256']
  p=o/(key+'.tar.xz');p.write_bytes(raw);unpack(raw,o/key)
 print('ACTUAL_EXACT_FINAL_SOURCE_PINS_AND_CURRENT_ROOT_IMMUTABLE_LIVE_ONLY',b['actual_approved_latest_root_sha256'],len(q['source_pins']),flush=True)
if __name__=='__main__':main(*sys.argv[1:])
