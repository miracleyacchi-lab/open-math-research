#!/usr/bin/env python3
"""Validate actual proof receipts before any token, append only accepted staged raw; no root adoption."""
import base64,hashlib,json,os,pathlib,re,sys,tarfile,time,urllib.request,urllib.error
P=pathlib.Path;D=P(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest();hf=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
blob=lambda b:hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
M='ActualNativeHighRightSingleRemainderAlreadyPaidByOriginal679ExceptTwoAndThreeSmallWidthsDec29'
R='NativeFiveAfterActualOriginalSecondHighRightSingleRemainder679Dec29'
N='RectangularH3.Backwards107.YearEnd.'
SCHEMA='H3-ACTUAL-NATIVE-LLR-S1-LITERAL679-DEC29'
ORDER=['donor','final'];std3={'propext','Classical.choice','Quot.sound'}
SOURCE_PINS={'ActualNativeHighRightSingleRemainderAlreadyPaidByOriginal679ExceptTwoAndThreeSmallWidthsDec29.lean': 'fdf846a3d9a1353c112f7faa474c9cebfdb4de7d85955cbcf9127b14edf48e67', 'ActualNativeHighRightSingleRemainderAlreadyPaidByOriginal679ExceptTwoAndThreeSmallWidthsDec29.audit.lean': 'ba181324fb9c770289b16b36d2481906d384bbf94ce06e9eb5c515d74a2f7744', 'AuditActualSingleRemainderDonorDomainsOnlyDec29.lean': '5c2ed9af474e231be50e4a845f6edfee8edc3a4abc19fbb37a2b1c8775a2774c', 'AuditSavedOnlyActualNativeHighRightSingleRemainder679Dec29.lean': 'c2c62ca8cb6ffc8ef513bb42bb2f7720c70b5d4ea7f129d88133e78bde7b1a81', 'GuardedActualNativeCurrentOneHighRightAfterSingleRemainder679Dec29.lean': 'ef876940e8e857ed2db032279e70de71a93f72c340a568e8c26e82b7436c77c4', 'restore-actual-native-square-poly-donor-final-over-cold23-dec29.py': 'f3a4bad491b52cf9687d41ae7ce7d5c126ccec66b8aa98aab35a295134ce44ac', 'publish-only-actual-native-square-poly-on-LLR-R2-stages-dec29.py': '1704ba54361f61f2d0fbdb603e916bacdb21f9e5d95e9ee5943ca7977577065e', 'EXACT-ACCEPTED-SQUARE-POLY-ON-0bbad-FINAL-RESTORE-SPEC.json': '785fef8131645535a67523edc93d652be5f252f6c324157ff750001f3b84f8da', 'EXACT-PRIOR-0BBAD-AND-LITERAL-679-PROVIDERS-SOURCE-ONLY.json': '79b41a121cbc76407757d6de82a772edc95a083704f757bd05d85e9cd1199799', 'run-native-exact-s1-donor-and-current-LLR-graft-dec29.sh': 'd464bce15afafce765047e5e25c6da67c4e7ebff80614fb25957acc15e2673e9', 'restore-s1-original-three-fullCI-readonly-dec29.py': '984b4bb7f691cb9abd887fa86827f1932aa03b797ba16781f2ab3f3e56ea78ae', 'verify-live-s1-parent-pin-dec29.py': 'ba17f95e62b901f8042780a5e6bc5c7b95974c6fd8be4e29b20a82a8a95eecf0'}
ROOTS=['EXACT-DYNAMIC-LATEST-PARENT-PIN.json','ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json','ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json','ACTUAL-NEWER-PARENT-RESTORE-RECEIPT.json','ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json','ACTUAL-CURRENT-NATIVE-LLL-R4T-FRESH-RAW-RESTORE-RECEIPT.json','ACTUAL-S1-ORIGINAL-FULLCI-RAW-PINS.json','actual-s1-original-fullCI.tsv','actual-current-square-poly-cold25.log','actual-current-LLR-cold23.log','actual-current-R4T-cold16.log','actual-current-BOTH-cold14.log','actual-runtime-sha.log','actual-r4-transport-safe-retry.log','actual-s1-original-raw-restore.log','actual-s1-memory-gate.log','current-before-restoration.log','current-before-donor.log']
DONORLOG=['donor-ordinary-strict.log','donor-exact-type-std3.log','donor-saved-raw-audit.log','donor-independent-K.log']
FINALLOG=['stock-kernel.log','final-saved-raw-audit.log','final-independent-K.log']
def pair(ns):return [n for p in ns for n in [p,p+'.metrics.json']]
def logfile(d,n):
 q=json.loads(d[n+'.metrics.json']);assert q['actual_exit']==0 and q['reason'] is None
 return d[n].decode()
def checkK(d,n,m):
 t=logfile(d,n)
 assert 'replaying '+m in t.splitlines() and not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',t,re.I)
def raw(d,m):
 b=d[m+'.olean'];assert b.startswith(b'olean\x02\x014.33.1') and len(b)>0
 return {'module':m,'raw_bytes':len(b),'raw_sha256':H(b)}
def axes(a,count):
 assert len(a)==count and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',s))<=std3 for s in a)
def derive(d,stage):
 assert stage in ORDER
 for n,h in SOURCE_PINS.items():assert H(d[n])==h,n
 x=json.loads(d['EXACT-DYNAMIC-LATEST-PARENT-PIN.json']);parent=x['current_work_root']
 assert x['whole_inputs_closed']==4 and x['lean']=='4.33.1' and x['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474' and parent['sha256']==parent['object_sha256'] and parent['type']==f"RectangularH3.H3Exact ↔ {N}{parent['module']}.after"
 anchor='e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898'
 old=json.loads(d['ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json']);assert old['actual_raw_modules'][x['cold25_anchor']['module']+'.olean']==anchor and old['old_proof_replay'] is False and old['old_K_replayed'] is False
 assert H(d['ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json'])=='103a222d562e5dd218897de29d0272f843815292385af45133cedd619c86a23c'
 assert H(d['ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json'])=='0bc7e6afd16155f86237228a8f75c8391ebcd9be02c3c74866ded78a296ea04a'
 assert all(parent['sha256'] in d[n].decode() for n in ['current-before-restoration.log','current-before-donor.log'])
 if parent['sha256']!=anchor:
  assert x['additional_cold_overlay_hook'] and 'ACTUAL-S1-EXTRA-OVERLAY-RESTORE-RECEIPT.json' in d
  y=x['additional_cold_overlay_hook'];assert H(d[y['name']])==y['sha256']
 refs=json.loads(d['ACTUAL-S1-ORIGINAL-FULLCI-RAW-PINS.json']);assert len(refs['rows'])==3
 assert [r['name'] for r in refs['rows']]==[N+'NativeEveryOriginalHighPivotWithPzeroIntegralWide29AndOriginalSector40SevenThrough184Width3499Dec29',N+'U2FullyPaid679AndTrueScalar661Dec26','RectangularH3.Gale.m2_true_ceil_pays_712_1011']
 assert refs['rows'][0]['sha256']=='c7690d6d77bdb65fb086f4b6138d21c4750f75df4e468c32383bb888266ed2e8'
 assert refs['rows'][1]['sha256'] in ['b830f7cb8050af3c4d9fc838c7716940540c0e0900fab2065336e563862de87f','8a7a18cc36c606f19d02edce682725aaa302b4988d77cbcbd8d3a0089d12b6e2']
 assert refs['rows'][2]['sha256']=='977c8d00713d636150c6f017a623f540c6fe7fa690da94f0e8bd9f8a9e0f3c99'
 assert all(n in d for n in ROOTS+pair(DONORLOG))
 logfile(d,'donor-ordinary-strict.log')
 a=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',logfile(d,'donor-exact-type-std3.log'));axes(a,4)
 assert 'INDEPENDENT_SAVED_NATIVE_S1_DONOR_EXACT_ORIGINAL_20_DOMAINS_AND_GRIDSPAN' in logfile(d,'donor-saved-raw-audit.log').splitlines()
 checkK(d,'donor-independent-K.log',M);dr=raw(d,M)
 receipt={'stage':stage,'actual_accepted':True,'actual_parent_module':parent['module'],'actual_parent_sha256':parent['sha256'],'actual_parent_type':parent['type'],'actual_parent_git_source':parent['git_source'],'whole_inputs_closed':4,'whole_U2_closed':False,'whole_H3_closed':False,'no_new_whole_input_increment':True,'no_prior_math_or_K_replay':True,'actual_donor':dr,'actual_donor_fqn':N+'actual_current_native_high_right_iff_append_only_exact_single_remainder_small_shapes_dec29','actual_donor_source_sha256':H(d[M+'.lean']),'ordinary_strict_exit0':True,'ordinary_exact_type_std3_exit0':True,'donor_saved_raw_20_domains_and_GridSpan_audit_exit0':True,'donor_independent_K_exit0':True}
 if stage=='final':
  assert parent['sha256'] in d['current-before-graft.log'].decode()
  s=logfile(d,'stock-kernel.log')
  assert 'ACTUAL_EXACT_NEW_NATIVE_LLR_ONLY_SINGLE_REMAINDER_SHAPE_OTHER_FIVE_LITERAL_IDENTICAL_THREE_DOCKECK_TRUE' in s.splitlines()
  assert len(re.findall(r'^ACTUAL_LLR_SINGLE_REMAINDER_679_ONLY_STOCK_DOCHECK_TRUE ',s,re.M))==3
  assert len(re.findall(r'^ACTUAL_LLR_SINGLE_REMAINDER_679_ONLY_ORIGINAL_FULLCI ',s,re.M))==9
  assert 'ACTUAL_LLR_SINGLE_REMAINDER_679_ONLY_EXACT_ORIGINAL_IFF_DEPENDENCIES 7 STD3' in s and 'ACTUAL_LLR_SINGLE_REMAINDER_679_ONLY_EXACT_ORIGINAL_IFF_DEPENDENCIES 0 STD3' in s
  axes(re.findall(r'STD3\s+\[([^\]]*)\]\s+visited=\d+',s),2)
  assert 'INDEPENDENT_SAVED_ACTUAL_NATIVE_HIGH_RIGHT_LLR_ONLY_SAME_H3EXACT_OTHER_LITERAL_FIVE_IDENTICAL_ORIGINAL_UNCHANGED_GUARD_DOMAINS' in logfile(d,'final-saved-raw-audit.log').splitlines()
  checkK(d,'final-independent-K.log',R);rr=raw(d,R)
  receipt.update(actual_module=R,actual_raw_sha256=rr['raw_sha256'],actual_raw_bytes=rr['raw_bytes'],actual_exact_type=f'RectangularH3.H3Exact ↔ {N}{R}.after',actual_changed_literal_path='LLR',other_five_literal_identical=True,actual_stock_new_checked_declarations=3,stock_doCheck_true=True,actual_original_fullCI_rows=9,actual_required_original_dependencies=7,std3_only=True,actual_saved_root_type_and_20_domains_audit=True,actual_final_independent_K_exit0=True)
 return receipt
def read_archive(a):
 d={}
 with tarfile.open(a,'r:xz')as t:
  z=0
  for e in t:
   assert e.isfile() and P(e.name).name==e.name and e.name not in d and e.size<128*1024*1024
   z+=e.size;assert z<600*1024*1024
   d[e.name]=t.extractfile(e).read()
 led={}
 for l in d['SHA256SUMS'].decode().splitlines():
  v,k=l.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',v) and k not in led;led[k]=v
 assert set(d)==set(led)|{'SHA256SUMS'} and all(H(d[k])==v for k,v in led.items())
 return d,led
def validate():
 a=P(os.environ['RUNNER_TEMP'])/'h3-native-LLR-s1-679-accepted';idx=a/'RETURN-READY.json'
 if not idx.exists():return None
 j=json.loads(idx.read_text());assert j['schema']==SCHEMA and j['whole_inputs_closed']==4 and j['no_whole_input_increment'] is True
 rows=j['actual_stages'];assert 1<=len(rows)<=2 and [r['stage'] for r in rows]==ORDER[:len(rows)]
 found=[];dr=None
 for row in rows:
  stage=row['stage'];p=a/row['archive'];assert p.name==row['archive'] and p.is_file() and not p.is_symlink() and 0<p.stat().st_size==row['bytes']<=128*1024*1024 and hf(p)==row['sha256']
  d,l=read_archive(p);r=derive(d,stage);assert row['actual_receipt']==r==json.loads(d['ACTUAL-'+stage.upper()+'-ACCEPTED-RECEIPT.json']) and len(d)==row['all_members_count'] and r['actual_parent_sha256']==j['actual_parent_sha256']
  if stage=='donor':dr=r['actual_donor']
  else:assert r['actual_donor']==dr
  found.append((row,p,l,H(d['SHA256SUMS'])))
  print('ACTUAL_NATIVE_S1_STAGE_PREVALIDATED',stage,row['sha256'],row['bytes'],flush=True)
 return a,idx,j,found
def main():
 if '--selftest' in sys.argv:
  try:derive({},'donor')
  except (AssertionError,KeyError):print('NATIVE_S1_PUBLISHER_REJECTS_EMPTY_SOURCE_ONLY_NO_TOKEN');return
  raise AssertionError('empty accepted')
 a=validate()
 if '--collect' in sys.argv:
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if a is None:f.write('ready=0\n');return
   _,idx,j,rows=a;dest=P(os.environ['RUNNER_TEMP'])/'h3-native-s1-indexed-accepted-artifact';dest.mkdir(exist_ok=False)
   for p in [idx]+[p for _,p,_,_ in rows]:os.link(p,dest/p.name);assert hf(p)==hf(dest/p.name)
   f.write('ready=1\naccepted_dir='+str(dest)+'\n')
  return
 assert a is not None
 if '--check-only' in sys.argv:return
 assert '--publish' in sys.argv
 _,idx,j,rows=a
 repo='miracleyacchi-lab/open-math-research';branch='research/rect-h3-global-lean-plan-20261219'
 assert os.environ['GITHUB_REPOSITORY']==repo and os.environ['GITHUB_REF_NAME']==branch and re.fullmatch(r'[0-9]+',os.environ['GITHUB_RUN_ID'])
 prefix='CI-REMOTE/Returns/Actual-Native-LLR-S1-Literal679-'+os.environ['GITHUB_RUN_ID']+'-'+rows[-1][0]['sha256']+'/'
 tok=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+repo;RAW='https://raw.githubusercontent.com/'+repo+'/'
 def api(m,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=m,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+tok,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=120)as f:return json.load(f)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError('GitHub '+m+' '+path+': HTTP '+str(e.code))from None
 head=api('GET','/git/ref/heads/'+branch)['object']['sha'];assert api('GET','/contents/'+prefix.rstrip('/')+'?ref='+head,allow404=True)is None
 entries=[];expected={};manifest=[]
 def put(n,b):
  hs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==hs
  assert base64.b64decode(api('GET','/git/blobs/'+hs)['content'])==b
  p=prefix+n;entries.append({'path':p,'mode':'100644','type':'blob','sha':hs});expected[p]=b
  return {'name':n,'path':p,'sha256':H(b),'bytes':len(b),'git_blob':hs}
 for x,p,l,ls in rows:
  with p.open('rb')as f:
   parts=[]
   while b:=f.read(8_000_000):parts.append(put(p.name+'.part%03d'%len(parts),b))
  manifest.append({**x,'member_sha256':l,'sha256sums_sha256':ls,'parts':parts})
 put('MANIFEST.json',(json.dumps({'schema':SCHEMA,'actual_parent_sha256':j['actual_parent_sha256'],'whole_inputs_closed':4,'official_adoption_pending_root_dual_readback':True,'actual_verified_stages':manifest},indent=2)+'\n').encode())
 put('RETURN-READY.json',idx.read_bytes())
 assert api('GET','/git/ref/heads/'+branch)['object']['sha']==head
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha'];rev=api('POST','/git/commits',{'message':'Preserve actual native LLR s1 literal679 checked stages only, no adoption','tree':tree,'parents':[head]})['sha']
 print('ACTUAL_NATIVE_S1_DETACHED_BEFORE_NONFORCE',rev,head,tree,prefix,flush=True)
 assert api('PATCH','/git/refs/heads/'+branch,{'sha':rev,'force':False})['object']['sha']==rev
 for p,b in expected.items():
  for i in range(4):
   try:
    with urllib.request.urlopen(RAW+rev+'/'+p,timeout=120)as f:y=f.read(len(b)+1)
    assert y==b;break
   except (AssertionError,OSError):
    if i==3:raise
    time.sleep(3*(i+1))
  print('ACTUAL_NATIVE_S1_IMMUTABLE_FULL_READBACK',p,len(b),H(b),flush=True)
 print('ACTUAL_NATIVE_S1_APPEND_COMMIT',rev,head,prefix,len(rows),flush=True)
if __name__=='__main__':main()
