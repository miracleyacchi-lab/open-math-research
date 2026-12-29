#!/usr/bin/env python3
"""Independent final custody gate for actual square/poly donor and
actual final native LLL stages. No token access before exact prevalidation.
Unique immutable append only; not an official H3 adoption.
"""
import base64,hashlib,json,os,re,struct,sys,tarfile,time,urllib.request,urllib.error,shutil
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research';BRANCH='research/rect-h3-global-lean-plan-20261219';ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
BASE='NativeFiveAfterActualOriginalSquareAndDedicatedSecondLeftOnActualHighRight184Dec29'
BASE_SHA='e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898'
HIGH='ActualNativePostSquarePolyPiecewiseHighLeftWidthWithExactOldPaidUnionAndAcceptedBDec29'
HIGHROOT='NativeFiveAfterActualPiecewiseHighLeftWidthOnSquarePolyCurrentDec29'
LOW='ActualNativeLowAxisEightThroughThirteenModerateDefectPaidByOriginalSixOrFivePivotChartDec29'
LOWROOT='NativeFiveAfterActualLowAxisModerateOriginalPivotsOnPiecewiseHighLeftDec29'
NS='RectangularH3.Backwards107.YearEnd.';ORDER=['high_donor','high_final','low_donor','low_final']
SCHEMA='H3-ACTUAL-NATIVE-PIECEWISE-THEN-LOW-LLL-DEC29';CAP=128*1024*1024
SOURCE_PINS={'ActualNativePostSquarePolyPiecewiseHighLeftWidthWithExactOldPaidUnionAndAcceptedBDec29.lean': '1610277df55e27b6e7c11ec14528e07acb85cf35b501efdb73f0fe56439ad373', 'ActualNativePostSquarePolyPiecewiseHighLeftWidthWithExactOldPaidUnionAndAcceptedBDec29.audit.lean': 'e53c3dadf163993ae87630aa19515e36a7fa58d3a360e603e1f022cff97b17b0', 'ActualNativeLowAxisEightThroughThirteenModerateDefectPaidByOriginalSixOrFivePivotChartDec29.lean': 'ec07b40b6f6789443aa24747c712ba3b70f3d74120acb767aec2983baf269a9d', 'ActualNativeLowAxisEightThroughThirteenModerateDefectPaidByOriginalSixOrFivePivotChartDec29.audit.lean': 'd1b05d7e2d167e5ea75d9d2ae39e5fb85dd0562e6f91776a2ea480a01c898d8e', 'ActualNativePiecewiseThenLowOnlyLLLStockDec29.lean': '75dfa6c5a7e44dff19e4735c0e25d75fcfb85b59e50d83fc88b9b963460472cb', 'AuditActualNativePiecewiseThenLowDonorAndRootDec29.lean': '8cf7ef4c004c5bca31be1fc2c95ca3140fed9c04cdc398886d55cce06633a924', 'restore-actual-native-square-poly-donor-final-over-cold23-dec29.py': 'f3a4bad491b52cf9687d41ae7ce7d5c126ccec66b8aa98aab35a295134ce44ac', 'EXACT-ACCEPTED-SQUARE-POLY-ON-0bbad-FINAL-RESTORE-SPEC.json': '785fef8131645535a67523edc93d652be5f252f6c324157ff750001f3b84f8da', 'publish-only-actual-native-square-poly-on-LLR-R2-stages-dec29.py': '1704ba54361f61f2d0fbdb603e916bacdb21f9e5d95e9ee5943ca7977577065e', 'verify-adopted-e30-square-poly-before-next-native-left-dec29.py': '331297df132e31c0a36de8370d6f3ca9107ced6b23a4e3a87fa7f530341dfe6a', 'run-native-piecewise-then-low-over-exact-e30-square-poly-dec29.sh': '7f72304e148d6d632cf4372870882c214fc3ca522ae18d392c3e997d7503c9a9', 'pack-actual-native-piecewise-low-stages-dec29.py': 'ac285f900b5071da4980a36b6800bc93387b47c12795a19b533da826a380fa51', 'R2-OBSERVED-HEIGHT-ONLY-CORRECTION-RECEIPT.json': 'd9f6f1a7c5b0e17e3cfda3c0a6f5ac922e878a384e7c2a439fa5b9df52db7bce', 'ACTUAL-R1-HIGH-ORDINARY-STRICT-HEIGHT-FAILURE-EXCERPT.log': '6569be46221634f2beb09cc5bdfeefce6a59e224b7a29349885351879296fe65'}
def hb(b):return hashlib.sha256(b).hexdigest()
def hf(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def imports(x):
 assert x[:13]==b'olean\x02\x014.33.1';q=lambda i:struct.unpack_from('<Q',x,i)[0];b=q(80);off=lambda i:q(i)-b;r=off(88);assert x[r+6]==5
 a=off(r+8);assert x[a+7]==246;n=q(a+8);assert n==q(a+16) and n<10000
 def name(p):
  if p==1:return ''
  po=p-b;assert x[po+7]==1;pa=name(q(po+8));s=off(po+16);k=q(s+8)-1;assert x[s+7]==249 and k<10000
  return(pa+'.'if pa else '')+x[s+32:s+32+k].decode()
 return[name(q(off(a+24+8*i)+8))for i in range(n)]
def logfile(data,n,exit0=True):
 m=json.loads(data[n+'.metrics.json']);
 if exit0:assert m['actual_exit']==0 and m['reason'] is None
 return data[n].decode()
def checkedK(data,n,module):
 x=logfile(data,n);assert 'replaying '+module in x.splitlines() and not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',x,re.I)
def raw_info(data,rec,expected_imports=None):
 x=data[rec['module']+'.olean'];assert len(x)==rec['raw_bytes'] and hb(x)==rec['raw_sha256'] and x[:13]==b'olean\x02\x014.33.1'
 if expected_imports is not None:assert imports(x)==expected_imports
 return x
def std(data):
 a=re.findall(r'STD3\s+\[([^\]]*)\]\s+visited=(\d+)',data);assert a and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',s))<={'Quot.sound','Classical.choice','propext'} and int(v)>0 for s,v in a);return len(a)
def validate_stage(q,data,prior):
 stage=q['stage'];r=q['actual_receipt'];assert stage in ORDER
 phase,kind=stage.split('_');M,R,P0,FQN,fullci,req=(HIGH,HIGHROOT,BASE,'actual_native_post_square_poly_left_iff_with_exact_piecewise_high_left_width_dec29',12,9) if phase=='high' else (LOW,LOWROOT,HIGHROOT,'actual_native_post_square_poly_piecewise_left_iff_after_original_low_moderate_rectangle_dec29',14,5)
 sha=BASE_SHA if phase=='high' else prior['high_final']['actual_raw_sha256']
 assert q['actual_accepted'] is True and q['archive']==f'H3-Actual-Native-Piecewise-Low-LLL-e30a5a4f-{stage}-Dec29.tar.xz' and json.loads(data['ACTUAL-'+stage.upper()+'-ACCEPTED-RECEIPT.json'])==r
 assert all(hb(data[n])==s for n,s in SOURCE_PINS.items())
 assert r['stage']==stage and r['actual_accepted'] is True and r['phase']==phase and r['kind']==kind and r['actual_parent_module']==P0 and r['actual_parent_sha256']==sha and r['actual_adopted_base_sha256']==BASE_SHA and r['whole_inputs_closed']==4 and r['whole_U2_closed'] is False and r['whole_H3_closed']is False and r['no_new_whole_input_increment']is True and r['no_prior_math_or_K_replay'] is True
 assert r['actual_donor_fqn']==NS+FQN and r['actual_donor_source_sha256']==SOURCE_PINS[M+'.lean'] and r['actual_fullCI_rows']==fullci and r['actual_required_original_dependencies']==req and r['actual_donor']['module']==M
 assert all(r[x]is True for x in ('ordinary_strict_exit0','ordinary_exact_type_std3_exit0','donor_saved_raw_type_scope_audit_exit0','donor_independent_K_exit0','actual_original_fullCI_and_std3'))
 p=json.loads(data['ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json']);assert p['actual_raw_modules'][BASE+'.olean']==BASE_SHA and p['actual_raw_modules']['ActualOriginalSecondAnyScopeSquareAndDedicatedExactGuardAfterCurrentNativeDec29.olean']=='02c55d56ea37d70140f20c49faadf62a726e7a4396abb8fda09485e8b7f330ec'
 assert p['actual_archive_member_counts']==[40,38] and p['old_proof_replay']is False and p['old_K_replayed']is False and p['actual_publisher_git']=='92cd44034714b6ebd3e7ca90f141f34a9b1dabbe' and p['manifest_sha256']=='6cfb208f058370c12d39216fe4b5244314c22bb4c9b733a4c8f682d354adbd0e'
 assert hb(data['ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json'])=='103a222d562e5dd218897de29d0272f843815292385af45133cedd619c86a23c'
 assert 'ACTUAL_SQUARE_POLY_EXACT_TWO_RAW_OVERLAY_NO_PREVIOUS_PROOF_REPLAY '+BASE_SHA in data['actual-current-square-poly-cold25.log'].decode().splitlines()
 llr=json.loads(data['ACTUAL-NEWER-PARENT-RESTORE-RECEIPT.json']);lr=json.loads(data['ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json']);assert llr['actual_root']==lr and llr['raw_proof_replay']is False and llr['old_K_replayed']is False and llr['actual_new_raws']['ActualNativeW193FortiethGateAndOriginalSector40DirectNecessaryConditionConsumeTheExistingPure3499BoundDec29.olean']=='c8a9ac3a9960f026cca32831ebac5bf9c6d92d5c16fb90f2e960e03cdec72e9f'
 assert hb(data['ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json'])=='0bc7e6afd16155f86237228a8f75c8391ebcd9be02c3c74866ded78a296ea04a'
 assert all(BASE_SHA in data[n].decode() for n in ['current-before-donor.log','current-before-graft.log']) and 'ACTUAL_FIXED_RUNTIME_SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in data['actual-runtime-sha.log'].decode()
 x=raw_info(data,r['actual_donor']);im=[n for n in imports(x)if n!='Init']
 assert im==(['ActualOriginalSecondAnyScopeSquareAndDedicatedExactGuardAfterCurrentNativeDec29','ActualNativeW193FortiethGateAndOriginalSector40DirectNecessaryConditionConsumeTheExistingPure3499BoundDec29','Mathlib.Tactic.Ring','Mathlib.Tactic.Linarith','Mathlib.Tactic.Zify']if phase=='high' else [HIGH])
 logfile(data,'donor-ordinary-strict.log');checkedK(data,'donor-independent-K.log',M)
 ax=logfile(data,'donor-exact-type-std3.log');a=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',ax);assert len(a)==4 and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',s))<={'Quot.sound','Classical.choice','propext'}for s in a)
 assert f'INDEPENDENT_SAVED_NATIVE_{phase}_DONOR_EXACT_GUARD_AND_ORIGINAL_SCOPE' in logfile(data,'donor-saved-raw-audit.log').splitlines()
 stock=logfile(data,'stock-kernel.log',kind=='final');marker=f'ACTUAL_NEW_NATIVE_{phase}_DONOR_EXACT_ORIGINAL_FULLCI_STD3';assert marker in stock.splitlines();pref=stock.split(marker,1)[0]
 assert len(re.findall(r'^ACTUAL_PIECEWISE_LOW_ORIGINAL_FULLCI ',pref,re.M))==fullci and f'ACTUAL_PIECEWISE_LOW_EXACT_ORIGINAL_DEPENDENCIES {req} STD3' in pref and std(pref)==1
 if kind=='final':
  assert prior[phase+'_donor']['actual_donor']==r['actual_donor'] and r['actual_module']==R and r['actual_exact_type']==f'RectangularH3.H3Exact ↔ {NS}{R}.after' and r['actual_changed_literal_path']=='LLL' and r['other_five_literal_identical'] is True and r['actual_stock_new_checked_declarations']==3
  assert all(r[x]is True for x in ('stock_doCheck_true','std3_only','actual_saved_root_type_scope_other_five_audit','actual_final_independent_K_exit0'))
  raw_info(data,{'module':R,'raw_bytes':r['actual_raw_bytes'],'raw_sha256':r['actual_raw_sha256']},[P0,M])
  assert f'ACTUAL_NATIVE_{phase}_LLL_ONLY_OTHER_FIVE_IDENTICAL_THREE_STOCK_DOCHECK_TRUE'in stock.splitlines() and len(re.findall(r'^ACTUAL_PIECEWISE_LOW_LLL_STOCK_DOCHECK_TRUE ',stock,re.M))==3 and std(stock)==2
  assert f'INDEPENDENT_SAVED_NATIVE_{phase}_LLL_ONLY_SAME_H3EXACT_OTHER_FIVE_LITERAL_IDENTICAL'in logfile(data,'final-saved-raw-audit.log').splitlines();checkedK(data,'final-independent-K.log',R)
 return r
def validate():
 D=P(os.environ['RUNNER_TEMP'])/'h3-native-piecewise-low-accepted';idx=D/'RETURN-READY.json'
 if not idx.exists():return None
 q=json.loads(idx.read_text());assert q['schema']==SCHEMA and q['actual_parent_sha256']==BASE_SHA and q['whole_inputs_closed']==4 and q['no_whole_input_increment'] is True
 stages=q['actual_stages'];assert 1<=len(stages)<=4 and [x['stage']for x in stages]==ORDER[:len(stages)] and sum(x['bytes']for x in stages)<=CAP
 listed={'RETURN-READY.json'}|{x['archive']for x in stages};actualNames={f.name for f in D.iterdir()};assert listed<=actualNames
 if actualNames-listed:print('UNINDEXED_LATER_STAGE_BYTES_IGNORED',sorted(actualNames-listed),flush=True)
 accepted={};rows=[]
 for x in stages:
  a=D/x['archive'];assert P(x['archive']).name==x['archive'] and a.is_file() and not a.is_symlink() and 0<a.stat().st_size==x['bytes']<=CAP and hf(a)==x['sha256'];data={}
  with tarfile.open(a,'r:xz')as t:
   total=0
   for e in t:
    assert e.isfile() and P(e.name).name==e.name and e.name not in data and 0<=e.size<=CAP
    total+=e.size;assert total<=600*1024*1024
    data[e.name]=t.extractfile(e).read()
  ledger={}
  for l in data['SHA256SUMS'].decode().splitlines():
   v,k=l.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',v) and k not in ledger;ledger[k]=v
  assert len(data)==x['all_members_count'] and set(data)==set(ledger)|{'SHA256SUMS'} and all(hb(data[k])==v for k,v in ledger.items())
  r=validate_stage(x,data,accepted);accepted[x['stage']]=r;rows.append((x,a,ledger,hb(data['SHA256SUMS'])))
  print('ACTUAL_PIECEWISE_LOW_STAGE_PREVALIDATED',x['stage'],x['sha256'],x['bytes'],flush=True)
  del data
 return D,idx,q,rows

def selftest():
 assert len(SOURCE_PINS)==14 and len(ORDER)==4
 for q in ({},{'stage':'high_final','actual_receipt':{'actual_accepted':True}}):
  try:validate_stage(q,{}, {})
  except (AssertionError,KeyError):continue
  raise AssertionError('synthetic invalid record accepted')
 print('PIECEWISE_LOW_SOURCE_ONLY_PUBLISHER_SCHEMA_TEST_OK_NO_ACTUAL_PROOF_OR_TOKEN',flush=True)
def main():
 if '--selftest'in sys.argv:selftest();return
 actual=validate()
 if '--collect'in sys.argv:
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if actual is None:f.write('ready=0\n');return
   # Artifact fallback includes only independently prevalidated indexed
   # exact files; an interrupted later archive/index cannot hide earlier.
   root,idx,q,stages=actual;subset=P(os.environ['RUNNER_TEMP'])/'h3-native-piecewise-low-indexed-accepted-artifact';subset.mkdir(exist_ok=False)
   for p0 in [idx]+[a for _,a,_,_ in stages]:
    target=subset/p0.name;os.link(p0,target);assert hf(target)==hf(p0)
   f.write('ready=1\naccepted_dir='+str(subset)+'\n')
  return
 if actual is None:raise RuntimeError('no actual accepted stage')
 if '--check-only'in sys.argv:return
 D,idx,q,stages=actual;run=os.environ['GITHUB_RUN_ID'];assert re.fullmatch('[0-9]+',run)
 identity=stages[-1][0]['sha256'];unique=ROOT+f'Actual-Native-Piecewise-Low-LLL-e30a5a4f-{run}-{identity}/'
 # Only now, after independently verified actual archive and proof receipts.
 tok=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+REPO;RAW='https://raw.githubusercontent.com/'+REPO+'/'
 def api(method,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=method,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+tok,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=180)as resp:return json.load(resp)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError(f'GitHub API {method} {path}: HTTP {e.code}')from None
 entries=[];manifest=[];head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head) and api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 def put(n,b):
  gs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs;assert base64.b64decode(api('GET','/git/blobs/'+gs)['content'])==b
  entries.append({'path':unique+n,'mode':'100644','type':'blob','sha':gs});return gs
 for x,a,ledger,ls in stages:
  parts=[]
  with a.open('rb')as f:
   while b:=f.read(8_000_000):
    n=a.name+f'.part{len(parts):03d}';gs=put(n,b);parts.append({'name':n,'path':unique+n,'bytes':len(b),'sha256':hb(b),'git_blob':gs});print('ACTUAL_PIECEWISE_LOW_IMMUTABLE_BLOB',n,len(b),hb(b),gs,flush=True)
  assert 1<=len(parts)<=17 and sum(p['bytes']for p in parts)==x['bytes'];manifest.append({**x,'parts':parts,'member_sha256':ledger,'sha256sums_sha256':ls})
 docs={'MANIFEST.json':(json.dumps({'schema':q['schema'],'actual_parent_sha256':BASE_SHA,'whole_inputs_closed':4,'no_whole_input_increment':True,'actual_verified_stages':manifest,'official_adoption_pending_root_dual_readback': True},indent=2)+'\n').encode(),'RETURN-READY.json':idx.read_bytes()}
 for n,b in docs.items():put(n,b)
 # Serial branch CAS; never force. If actual branch moved, preserve detached
 # commit & exact printed blobs for root's safe recovery, do not recalculate.
 assert api('GET','/git/ref/heads/'+BRANCH)['object']['sha']==head
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha'];rev=api('POST','/git/commits',{'message':'Preserve actual native piecewise/low LLL verified stages only','tree':tree,'parents':[head]})['sha']
 print('ACTUAL_PIECEWISE_LOW_DETACHED_COMMIT_BEFORE_NONFORCE',rev,head,tree,unique,flush=True);assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_PIECEWISE_LOW_APPEND_COMMIT',rev,head,unique,flush=True)
 for x in manifest:
  hh=hashlib.sha256();z=0
  for p in x['parts']:
   for i in range(4):
    try:
     with urllib.request.urlopen(urllib.request.Request(RAW+rev+'/'+p['path'],headers={'Accept-Encoding':'identity'}),timeout=180)as f:b=f.read(p['bytes']+1)
     assert len(b)==p['bytes'] and hb(b)==p['sha256'] and blob(b)==p['git_blob'];break
    except (OSError,AssertionError):
     if i==3:raise
     time.sleep(i+1)
   hh.update(b);z+=len(b)
  assert z==x['bytes'] and hh.hexdigest()==x['sha256'];print('ACTUAL_PIECEWISE_LOW_PUBLIC_STAGE_WHOLE_READBACK',x['stage'],z,x['sha256'],flush=True)
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120)as f:assert f.read(len(b)+1)==b
 print('ACTUAL_PIECEWISE_LOW_ALL_PUBLIC_VERIFIED_STAGES',rev,unique,len(manifest),flush=True)
if __name__=='__main__':main()
