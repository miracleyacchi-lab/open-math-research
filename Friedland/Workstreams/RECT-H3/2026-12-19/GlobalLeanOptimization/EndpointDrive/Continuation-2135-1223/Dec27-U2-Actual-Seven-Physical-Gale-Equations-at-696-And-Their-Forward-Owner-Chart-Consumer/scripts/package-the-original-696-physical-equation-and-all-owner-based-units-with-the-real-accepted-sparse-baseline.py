from pathlib import Path as P
import hashlib,tarfile,io,json,sys,os,re
p=P(__file__).resolve().parent;b=p.parent/'restored-h3-1227'
h=lambda v:hashlib.sha256(v).hexdigest()
key=sys.argv[1];assert re.fullmatch('[A-Za-z0-9-]+',key)
mods=sys.argv[2:];assert mods
members={};records={}
for m in mods:
 d=p/'future-ordinary-units'/m;v=json.loads((d/'source-inputs.json').read_bytes());assert v['module']==m
 dist=[P(x)for x in v['physical_path'].split(':')]
 pins={}
 for module,sha in v['parent_objects'].items():
  rel=module.replace('.','/')+'.olean';f=next(q/rel for q in dist if (q/rel).is_file());assert h(f.read_bytes())==sha
  pins[module]=sha
 for x in (m+'.lean',m+'.olean',m+'.audit.lean'):
  members['delta/'+x]=(d/x).read_bytes()
 for phase in ['strict','audit','K']:
  t=d/(phase+'.time');assert t.is_file() and t.read_text().strip().endswith('exit=0'),(m,phase)
  for ext in ['time','log']:members['evidence/'+m+'/'+phase+'.'+ext]=(d/(phase+'.'+ext)).read_bytes()
 records[m]={k:v[k]for k in ('terms','source_sha256','audit_sha256','parent_objects')};records[m]['raw_sha256']=h((d/(m+'.olean')).read_bytes())
records['scope']='各定理の正確な型をverified-typesに限って受理。全域H3・九入力・新cutは不変。Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。旧復旧476/476を再計算しない。'
members['input-and-raw-pins.json']=(json.dumps(records,indent=2,ensure_ascii=False)+'\n').encode()
for f in [P(__file__),p/'single-fifo-ticket-future-ordinary-official-root-checks.py',p/'one-ordinary-math-unit-without-duplicate-work-on-original-twelve-and-all-true-physical-banks-after-official-cold.py']:members['scripts/'+f.name]=f.read_bytes()
members['replay-differential.py']=b'''from pathlib import Path as P
import os,json,hashlib,subprocess as S,re
d=P(__file__).resolve().parent;env={**os.environ,'LEAN_PATH':str(d/'delta')+':'+os.environ['LEAN_PATH']};base=[P(z)for z in env['LEAN_PATH'].split(':')]
cs=json.loads((d/'input-and-raw-pins.json').read_bytes());del cs['scope']
for m,v in cs.items():
 for p,h in v['parent_objects'].items():
  rel=p.replace('.','/')+'.olean';f=next(x/rel for x in base if (x/rel).is_file());assert hashlib.sha256(f.read_bytes()).hexdigest()==h
 for c in [['lean','-j1','-M6000','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],['lean','-j1','-M6000','-DwarningAsError=true',m+'.audit.lean'],['leanchecker','-v',m]]:
  S.run(c,check=True,env=env,cwd=d/'delta')
 assert hashlib.sha256((d/'delta'/(m+'.olean')).read_bytes()).hexdigest()==v['raw_sha256']
'''
refs=p.parent/'h3-recovery-1227/u5-port-join/source38/PaperPackage38/references/Friedland-V24.tex';members['input/V24-SHA256.txt']=(h(refs.read_bytes())+'\n').encode()
members['README.ja.txt']='新規の空ディレクトリで展開しSHA256SUMSを照合。統一manifestとBank89、selected物理親のpinを用意し、固定runtimeをPATH、正本.oleanのディレクトリをLEAN_PATHに設定。replay-differential.pyが各親SHA照合、元源から同一raw再構成、型/公理表示、独立カーネルによる検証を逐次行う。完全offline総展開ではない。型で必要とされる条件を取り除いたと解釈しない。'.encode()
d=p/'true696-seven-by74-original-F1009'
index=p/'actual-readback-and-pinned-Library-ids-entire-180-native-matmul-receipts.json'
assert h(index.read_bytes())=='b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d'
members['reference/actual180-Library-and-archive-index.json']=index.read_bytes()
members['reference/immutable-original-marks-and-numeric-product-sources.json']=(json.dumps({
 'canonicalRawMarkArchive_sha256':'25dc9443f29fcc5004ffafc303039243d947d277ac0db23e6bf294b5ac055b39',
 'canonicalRawMarkArchive_Library':'libfile_fde3_f-f2b0be05f5988191a00babc585df2880_d793ecd50af08191a0a41d7e23b43661',
 'canonicalRawMarkArchive_file':'file_00000000deb091f79e5d73d788efd37b',
 'canonicalRawMarkGit':'302fcb45bb6b5ff473df7533a848d5fdc0e0a079',
 'physicalProductGit':'ca81c74e03bba6d7ce4bfd09bda48fbfdf8fc3b8',
 'numericArchiveIndexGit':'4ba75617bc8b4f6a0c573b6480296fa645ff3691',
 'sourceImplementationGit':'7f08f1f2de023d77f17da76d435caec896accb05','correctedCastSourceGit':'f71dbf19bca5d1d758e8fd4c7e184046c7809ceb',
 'scope':'Only the named Lean declarations and their audited hypotheses. No acceptance of the whole RawFieldDirect from numerical matrices unless the audited declaration has exactly that conclusion with no remaining hypotheses.'},indent=2)+'\n').encode()
for gen in ['generate-sparse-real-mark-table-and-true-terminal-minors-lean.py','directly-repair-the-two-reported-native-cast-and-application-parent-issues-and-preserve-the-original.py','generate-exact-six-postquotient-native-coefficient-edges-as-one-joint-monomorphism.py','derive-the-common-real-seven-cell-owner-chart-and-the-two-row-orders.py','schedule-literal-six-edge-index-specialization-after-current-622-ticket-without-a-second-live-lean-check.py','derive-the-four-actual-before-quotient-native-vectors-and-physically-consume-the-six-receiver-projections.py','single-durable-priority-queue-for-the-actual-six-696-edges-and-622-physical-marks.py']:
 members['original-source-generation/'+gen]=(d/gen).read_bytes()
members['reference/real-F766-and-working-differences.json']=json.dumps({'actualKFixedInputsRaw':'f7660081949f780671a2ef27854b12ecf7dcda3877eec0b0a58401e5ea0a3151','KFixedInputsArchive':'a2b4ece020372984fe0a609302c16fa05143ffaf0c7000d3ecc9339adf23e969','KFixedInputsGit':'24378b53058bdf4db56d492ded889b04e0165bf3','original6ProjectionSourceGit':'8879709514a342be42bf6165c2442dddde1a5291','physical622typedSourceGit':'134fa62569648f63131eae2d6fafccb6d61a0b28','caution':'The next source and cold must have actual type/kernel acceptance; no credit from raw saved separately.'},indent=2).encode()
members['reference/source-for-original-real-receiver-and-all-74-owners.json']=json.dumps({'genuine6K':'9587e35f5de4a7ebb2f00dac41babea3c415dc85fb70a7bc7983775b653a3df9','genuine622K':'5f50f103ea227675f2798194aa7c0cb679cf98a9ae08f0ebe3548eb8381ec9e6','genuine4beforeK':'be431ca9c4e190d43ef955b4ce7b548855fd79271f2bf2e36c018c4f54a6efdf','explicitNativeReceiver0AndOwnerSource':'c8e7c8969ad179db6bf6c1201d1512268433f9a5cd4791dd9303728ac5c276b3','trueAssembly518SourceOnly':'97e98533db03188bff7b4ee5056041bd7b8de2c587b4ef175f671baf61721bae'},indent=2).encode()
members['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(members.items())).encode()
out=p/('H3-U2-Independent-K-Verified-Genuine-'+key+'-after-Certified-4975-Dec27.tar.xz')
if not out.exists():
 with tarfile.open(out,'x:xz')as tar:
  for n,v in sorted(members.items()):
   ti=tarfile.TarInfo(n);ti.size=len(v);tar.addfile(ti,io.BytesIO(v))
with tarfile.open(out)as tar:assert len(tar.getnames())==len(members) and all(tar.extractfile(n).read()==v for n,v in members.items())
print(out.name,out.stat().st_size,len(members),h(out.read_bytes()),flush=True)
