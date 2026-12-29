#!/usr/bin/env python3
"""Collect real independently accepted stages immediately, no official root."""
from pathlib import Path as P
import sys,os,json,re,hashlib,tarfile,shutil
assert len(sys.argv)==2 and sys.argv[1] in {'biplane','active29'}
lane=sys.argv[1];rt=P(os.environ['RUNNER_TEMP']);run=os.environ['GITHUB_RUN_ID']
src=rt/f'fa-geometry-native-immutable-inputs-{run}'
w=rt/f'fa-geometry-{lane}-new-only-{run}'
delivery=rt/f'fa-geometry-actual-historical-e30-physical-logs-{run}'
accepted=rt/f'fa-geometry-{lane}-accepted-return';diag=rt/f'fa-geometry-{lane}-diagnostics-return'
accepted.mkdir();diag.mkdir()
H=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest();std={'propext','Classical.choice','Quot.sound'}
root='e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898'
def copy(f,to):
 assert f.is_file() and not f.is_symlink()
 to.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,to);assert H(to)==H(f)
def metric(f):
 v=f.read_text().strip();assert v.endswith(' exit=0'),v;return v
def axes(f,wanted):
 s=f.read_text();rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
 assert len(rows)==len(wanted) and {n for n,_ in rows}==set(wanted)
 st=sorted({x for _,a in rows for x in a.replace(',',' ').split()})
 assert set(st)<=std and 'sorryAx'not in s and 'error:'not in s
 return st
def K(f,m):
 s=f.read_text();assert 'replaying '+m in s.splitlines() and not re.search(r'sorryAx|error:|panic:|memory exception',s,re.I)
def required_parent(out):
 # Same exact historical raw-only restoration, not replay. Small actual evidence only.
 for n in ['ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json','ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json','ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json','ACTUAL-CURRENT-NATIVE-LLL-R4T-FRESH-RAW-RESTORE-RECEIPT.json','actual-runtime-sha.log','fa-geometry-cold-base-ready.log']:
  copy(delivery/n,out/'restore'/n)
 copy(src/'actual-historical-e30-manifest.json',out/'restore'/'actual-historical-e30-manifest.json')
 copy(src/'geometry-source-inputs'/'DORMANT-ONE-HISTORICAL-NATIVE-COLD25-TWO-INDEPENDENT-LANES-PROVENANCE.json',out/'restore'/'DORMANT-ONE-HISTORICAL-NATIVE-COLD25-TWO-INDEPENDENT-LANES-PROVENANCE.json')
def archive_stage(out,m,record):
 required_parent(out)
 (out/'ACTUAL-ACCEPTED-RECEIPT.json').write_text(json.dumps(record,indent=2)+'\n')
 fs=sorted(p for p in out.rglob('*')if p.is_file())
 (out/'SHA256SUMS').write_text(''.join(f'{H(q)}  {q.relative_to(out)}\n'for q in fs))
 a=accepted/f'H3-Actual-FA-Shared-E30-{m}-Dec29.tar.xz'
 with tarfile.open(a,'w:xz')as t:
  for q in sorted(p for p in out.rglob('*')if p.is_file()):t.add(q,arcname=str(q.relative_to(out)),recursive=False)
 with tarfile.open(a,'r:xz')as t:
  assert len(t.getmembers())==len(fs)+1
  assert all(hashlib.sha256(t.extractfile(str(p.relative_to(out))).read()).hexdigest()==H(p)for p in fs)
 record.update(archive=a.name,archive_sha256=H(a),archive_bytes=a.stat().st_size,archive_members=len(fs)+1)
 shutil.rmtree(out)
 print('ACTUAL_FA_NEW_INDEPENDENT_ACCEPTED_STAGE',m,record['raw_sha256'],record['archive_sha256'],record['exact_named_num'],flush=True)
 return record
def copy_module_facets(out,m):
 raw=w/(m+'.olean');assert raw.is_file() and raw.stat().st_size>0
 copy(raw,out/raw.name)
 for x in sorted(w.glob(m+'.olean.*')):copy(x,out/x.name)
 for e in ('.ir','.ir.sig','.ilean'):
  x=w/(m+e)
  if x.is_file():copy(x,out/x.name)
 return raw
def biplane_stage(selected):
 T='SelectedActualOriginalBiplane68ThreeSevenNativePhysicalDec29';G='ActualOriginalBiplane68ThreeSevenDirectNativeGridDec29';m=T if selected else G
 raw=w/(m+'.olean')
 if not raw.is_file():return None
 c=src/'biplane-restored'/'core-preflight';b=src/'biplane-restored'/'donor45';q=src/'R4-exact-new-source'/'biplane'
 if selected:
  wanted=['RectangularH3.Biplane68.grid','Area68_3_7.ready','RectangularH3.Sectors67.fits']
  mm={'selector':metric(w/'selector.metrics'),'type':metric(w/(m+'.type.metrics')),'K':metric(w/(m+'.kernel.metrics'))}
  s=(w/'selector.log').read_text()
  assert 'ACTUAL_EXACT_FIXED_STOCK_HEADER_AND_FACET_PREFLIGHT_PASS'in(w/'actual-native-header-facet-preflight.log').read_text()
  assert len(re.findall(r'^ACTUAL_LIVE_NATIVE_EXACT_FULL_CI_BOUNDARY ',s,re.M))==10
  assert 'ACTUAL_NATIVE10_AND_FIXED_STANDARD_CANDIDATE_INVENTORY_PASS 632; original FullCI duplicate7 matched'in s
  assert set(re.findall(r'^EXACT_FINAL_ORIGINAL_TARGET (\S+)$',s,re.M))==set(wanted)
  assert 'ACTUAL_SELECTED_RAW_CUSTODY 45'in s and re.search(r'^ACTUAL_DO_CHECK_ORIGINAL ',s,re.M)
 else:
  pr='RectangularH3.Backwards107.YearEnd.NativeActualBiplane68ThreeSevenDec29.'
  wanted=[pr+'original_biplane_three_seven_exact_rank_and_native_grid_dec29',pr+'actual_FA113_original_Biplane_three_seven_grid_dec29']
  mm={q:metric(w/(m+'.'+q+'.metrics'))for q in ['strict','type','kernel']}
 s=axes(w/(m+'.type-axioms.log'),wanted);K(w/(m+'.kernel.log'),m)
 out=accepted/('selected'if selected else'grid2');out.mkdir()
 raw=copy_module_facets(out,m)
 for n in ('Audit'+m+'.lean',m+'.type-axioms.log',m+'.type.metrics',m+'.kernel.log',m+'.kernel.metrics'):
  copy(w/n,out/n)
 if selected:
  for n in ('selector.log','selector.metrics','actual-native-header-facet-preflight.log','actual-absolute-raw-providers.tsv','donor45-byte-check.log','core-receipt-byte-check.log','lean.version'):
   copy(w/n,out/n)
  for n in ('EXACT-CANDIDATE-108-BASE-NATIVE8-STOCK100-IMPORTS-SOURCE-ONLY.txt','ACTUAL-MINIMAL-NATIVE8-HEADER-CLOSURE-READONLY-EXACT-E30-NATIVE-PINS.json'):
   copy(c/n,out/'source-pins'/n)
  for n in ('SelectActualOriginalBiplane68ThreeSevenOnNativeStockDec29.lean','EXACT-ACTUAL-632-NONLOCAL-STANDARD-NAMES-ONLY.txt','EXACT-ACTUAL-632-ORIGINAL-STANDARD-OWNER-METADATA.tsv','BIPLANE-R4-EXACT-632-SOURCE-PIN-DIFF.json','preflight-exact-native-and-standard-header-full-facets-no-proof.py','verify-exact-observed-Biplane632-metadata-only-patch.py','run-biplane37-on-already-verified-native-cold-root-R4-exact632-no-old-replay.sh','SHA256SUMS'):
   copy(q/n,out/'source-pins'/('exact632-'+n))
  for n in ('exact632-patch-byte-check.log','exact632-source-inverse-check.log'):copy(w/n,out/n)
  for n in ('EXACT-45-ORIGINAL-RAW-PROVIDERS.tsv','EXACT-NATIVE10-LIVE-FQN-ORIGINAL-OWNER.tsv','EXACT-REACHED-ORIGINAL-1578-NAME-PROVIDER-ROWS.tsv','EXACT-ONE-ROOTS-AND-REQUIRED-NATIVE10.txt','SHA256SUMS'):
   copy(b/n,out/'source-pins'/('donor-'+n))
  if (w/'verified-native-header-facets').is_dir():
   for q in (w/'verified-native-header-facets').iterdir():
    if q.is_file() and q.stat().st_size<4*1024*1024:copy(q,out/'exact-header-facet-metadata'/q.name)
  copy(src/'geometry-source-inputs'/'ORIGINAL-E30-MAP-ONLY-PART-DESCRIPTOR.json',out/'source-pins'/'ORIGINAL-E30-MAP-ONLY-PART-DESCRIPTOR.json')
  copy(src/'R2-normalized-biplane-LP'/'ACTUAL-CAPTURED-ORIGINAL-LP-NORMALIZATION-METADATA.json',out/'source-pins'/'ACTUAL-CAPTURED-ORIGINAL-LP-NORMALIZATION-METADATA.json')
 else:
  for n in (m+'.lean',m+'.strict.log',m+'.strict.metrics'):
   copy(w/n,out/n)
 record={'status':'ACTUAL new selected native original or direct source consumer, not whole FA or root','module':m,'exact_named_num':len(wanted),'exact_theorems':wanted,'actual_named_exact_types_std3':True,'actual_standard_axioms':s,'actual_independent_K_exit0':True,'actual_selected_doCheck':selected,'actual_ordinary_strict':not selected,'actual_original_native10_FullCI_and_standard632':True,'prior_native_e30_raw_sha256':root,'metrics':mm,'raw_sha256':H(raw),'raw_bytes':raw.stat().st_size,'old_accepted_native_proof_replay':False,'root_changed':False,'whole_FA_closed':False}
 return archive_stage(out,m,record)
def active_stage(m):
 p=w/(m+'.ACTUAL-ACCEPTED-RECEIPT.json')
 if not p.is_file():return None
 r=json.loads(p.read_text());assert r['module']==m and r['actual_new_ordinary_frontend_strict_exit0'] and r['actual_independent_K_exit0'] and r['original_e30_parent_sha256']==root
 metrics={k:metric(w/(m+'.'+k+'.metrics'))for k in ('strict','type','kernel')}
 assert metrics==r['metrics'] and len(r['actual_exact_named_types'])==r['actual_named_num']
 assert r['actual_named_num']=={'ActualV24Active29ExactIntegerPiecePlanAndOriginalScalarBudgetSoundDec29':7,'ActualActive29RawLiteralIntegerCertificateNativeInitShapeDec29':7,'ActualActive29RawLiteralIntegerCertificateNativeInitSoundDec29':5}[m]
 s=axes(w/(m+'.type-axioms.log'),r['actual_exact_named_types']);assert s==r['actual_standard_axioms'];K(w/(m+'.kernel.log'),m)
 raw=w/(m+'.olean');assert H(raw)==r['raw_sha256'] and raw.stat().st_size==r['raw_bytes']
 rows={}
 for l in (w/(m+'.SHA256SUMS')).read_text().splitlines():
  h,n=l.split('  ',1);assert P(n).name==n and n not in rows and H(w/n)==h;rows[n]=h
 assert set(rows)==set(r['source_and_all_facets'])|{p.name}
 out=accepted/m;out.mkdir()
 for n in rows:copy(w/n,out/n)
 copy(w/(m+'.SHA256SUMS'),out/(m+'.SHA256SUMS'))
 copy(w/'ACTUAL-NATIVE-E30-OLD-PROVIDER-GUARD.json',out/'restore'/'ACTUAL-NATIVE-E30-OLD-PROVIDER-GUARD.json')
 copy(w/'ACTUAL-ORIGINAL-ACTIVE29-31-PRIOR-RAW-RESTORE-LOAD-ONLY-RECEIPT.json',out/'restore'/'ACTUAL-ORIGINAL-ACTIVE29-31-PRIOR-RAW-RESTORE-LOAD-ONLY-RECEIPT.json')
 copy(src/'R2-observed-source'/'SOURCE-ONLY-OBSERVED-EXACT-Piece-AND-COLLECTOR-FIELD-FIX.json',out/'restore'/'SOURCE-ONLY-OBSERVED-EXACT-Piece-AND-COLLECTOR-FIELD-FIX.json')
 copy(w/'ACTUAL-PRIOR-ACTIVE9-AND-PUREINIT2-RAW-ONLY-RESTORE-RECEIPT.json',out/'restore'/'ACTUAL-PRIOR-ACTIVE9-AND-PUREINIT2-RAW-ONLY-RESTORE-RECEIPT.json')
 copy(src/'R4-exact-new-source'/'active'/'R4-NEW-INTEGER-PIECE-NATIVE-INIT-EXACT-SOURCE-PROVENANCE.json',out/'restore'/'R4-NEW-INTEGER-PIECE-NATIVE-INIT-EXACT-SOURCE-PROVENANCE.json')
 for f in sorted(w.glob('Preflight*.log')):copy(f,out/'restore'/f.name)
 for f in sorted(w.glob('Preflight*.metrics')):copy(f,out/'restore'/f.name)
 r['exact_original_named_types_and_standards']=True
 r['exact_named_num']=r['actual_named_num']
 return archive_stage(out,m,r)
# Diagnostics always separate. Never infer acceptance from a raw alone.
old_raw_names={m+'.olean' for m in ['ActiveOwners29','ActiveRows29','ActiveBank29','ActualV24Active29ExactLiteralPositiveCertificateGeometryDec29','ActualV24Active29ExactLiteralPositiveCertificateToOriginalBoxGridDec29','ActualV24Active29ScalarOwnerSpreadBudgetPaysSameOriginalGridDec29','ActualActive29RawLiteralIntegerCertificateExecutableInitCoreDec29']}
for q in (w,delivery):
 if q.is_dir():
  for f in sorted(q.iterdir()):
   if f.name not in old_raw_names and f.is_file() and not f.is_symlink() and f.stat().st_size<20*1024*1024 and (f.suffix in {'.log','.json','.metrics','.txt','.version','.lean','.olean'}or f.name.endswith('SHA256SUMS')):
    copy(f,diag/q.name/f.name)
if lane=='biplane':
 for q in (src/'biplane-R2-lp-normalization.log',src/'R2-normalized-biplane-LP'/'ACTUAL-CAPTURED-ORIGINAL-LP-NORMALIZATION-METADATA.json'):
  if q.is_file():copy(q,diag/q.name)
outer=rt/f'fa-geometry-{lane}.outer.log'
if outer.is_file():copy(outer,diag/outer.name)
results=[];errors=[]
def safe(m,fn):
 try:
  r=fn()
  if r:results.append(r)
 except (AssertionError,OSError,ValueError,KeyError)as e:
  errors.append({'module':m,'error':repr(e)})
  print('NOT_ACCEPTED',m,repr(e),flush=True)
  for q in list(accepted.iterdir()):
   if q.is_dir():shutil.rmtree(q)
if lane=='biplane':
 safe('Biplane-selected',lambda:biplane_stage(True))
 if results:safe('Biplane-direct-grid2',lambda:biplane_stage(False))
else:
 for m in ['ActualV24Active29ExactIntegerPiecePlanAndOriginalScalarBudgetSoundDec29','ActualActive29RawLiteralIntegerCertificateNativeInitShapeDec29','ActualActive29RawLiteralIntegerCertificateNativeInitSoundDec29']:
  safe(m,lambda m=m:active_stage(m))
  if errors or not results or results[-1]['module']!=m:break
for q in list(accepted.iterdir()):
 if q.is_dir():shutil.rmtree(q)
(diag/'DIAGNOSTIC-STATUS.json').write_text(json.dumps({'lane':lane,'status':'diagnostic only','actual_accepted':[q['module']for q in results],'errors':errors,'root_changed':False},indent=2)+'\n')
if results:(accepted/'RETURN-READY.json').write_text(json.dumps({'lane':lane,'actual_stages':results,'root_changed':False},indent=2)+'\n')
with open(os.environ['GITHUB_OUTPUT'],'a')as f:f.write(f'ready={1 if results else 0}\n')
