from pathlib import Path as P
import hashlib
d=P(__file__).resolve().parent
previous=d/'advance_only_the_current_verified_compact_word_path_one_true_696_owner_or_group_at_a_time.py';t=previous.read_text()
pos=t.index('def generate(i,kind):')
t=t[:pos]+'''import importlib.util
bundle_spec=importlib.util.spec_from_file_location('native_696_single_fusion',d/'fuse_only_future_original_696_owner_receipts_after_the_first_true_split_owner_passes_all_three_stages_under_budget.py')
bundle=importlib.util.module_from_spec(bundle_spec);bundle_spec.loader.exec_module(bundle)
fusion_records=d/'future-only-physical-owner-fusion-records'
def fuse_alias(orig,n):
 with(d/'queue-configuration-source-additions.lock').open('a')as f:
  fcntl.flock(f.fileno(),fcntl.LOCK_EX);old=extra.read_bytes()if extra.is_file()else b'{}';v=json.loads(old)
  assert n in v and v[n]in {x['name'] for x in json.loads(cfg.read_bytes())}
  v[orig]=v[n];dst=extra.with_suffix('.bounded-fused-'+str(os.getpid()));dst.write_text(json.dumps(v,indent=2)+'\\n');dst.replace(extra)
def recover_unstarted_split_on_new_physical_fusion_diagnostic():
 if not fusion_records.is_dir():return
 for f in fusion_records.glob('Owner*.json'):
  r=json.loads(f.read_bytes());i=r['family'];n=variants().get(r['bundle'],r['bundle']);never=fusion_records/('never-fuse-again-owner-'+str(i));mark=fusion_records/('split-after-'+str(i))
  if mark.exists():continue
  l=p/'future-ordinary-units'/n
  if not(l/'strict.time').exists():continue
  if not re.search(r'exit=(124|137)$',(l/'strict.time').read_text().strip()):continue
  assert not(q/(n+'.olean')).exists()
  for k,pin in r['members'].items():assert H((q/(k+'.lean')).read_bytes())==pin
  if not never.exists():never.write_text('Only the unused split variant may follow; no repeat of fused timeout.\\n')
  with(d/'queue-configuration-source-additions.lock').open('a')as lock:
   fcntl.flock(lock.fileno(),fcntl.LOCK_EX);vv=json.loads(extra.read_bytes())
   if vv.get(own(i))==n:
    del vv[own(i)];tmp=extra.with_suffix('.unfuse-'+str(os.getpid()));tmp.write_text(json.dumps(vv,indent=2)+'\\n');tmp.replace(extra)
  queue([(f'U2Actual696Owner{i}OnlyIts286Genuine*Dec27',35),(f'U2ActualSparse696OriginalOwner{i}Native286AndRow03Paired*Dec27',36),(own(i),37)])
  mark.write_text('Unissued split checked for unique inputs; fused source preserved.\\n');log('Distinct split of failed owner fusion '+str(i)+'; not same retry')
''' + t[pos:]
orig="""  S.run([sys.executable,str(d/'produce_one_owner_only_native_286_term_marked_polars_and_its_one_67dim_original_reduction_without_duplicate_dense_phase02_or_any_change_of_coordinate.py'),str(i)],check=True)
  queue([(f'U2Actual696Owner{i}OnlyIts286Genuine*Dec27',35),(f'U2ActualSparse696OriginalOwner{i}Native286AndRow03Paired*Dec27',36),(own(i),37)])"""
repl="""  if not all((q/(m+'.lean')).exists()for m in bundle.family(i)):
   S.run([sys.executable,str(d/'produce_one_owner_only_native_286_term_marked_polars_and_its_one_67dim_original_reduction_without_duplicate_dense_phase02_or_any_change_of_coordinate.py'),str(i)],check=True)
  record=fusion_records/('Owner'+str(i)+'.json');ready=None if (fusion_records/('never-fuse-again-owner-'+str(i))).exists() else bundle.emit(i)
  if ready:
   n,meta=ready;meta['bundle']=n;meta['pilot']=bundle.pilot();fusion_records.mkdir(exist_ok=True);raw=(json.dumps(meta,indent=2)+'\\n').encode()
   if record.exists():assert record.read_bytes()==raw
   else:record.write_bytes(raw)
   queue([(n,36)]);fuse_alias(own(i),n);log('Same exact original owner '+str(i)+'; seven unchanged bodies fused after actual fit of pilot0, one upcoming ticket instead of seven')
  else:queue([(f'U2Actual696Owner{i}OnlyIts286Genuine*Dec27',35),(f'U2ActualSparse696OriginalOwner{i}Native286AndRow03Paired*Dec27',36),(own(i),37)])"""
assert t.count(orig)==1;t=t.replace(orig,repl);line=' for order,kind,get in [([3,0,1,2]';assert t.count(line)==1;t=t.replace(line,' recover_unstarted_split_on_new_physical_fusion_diagnostic()\n'+line);t=t.replace('Armed compact-words original one-at-a-time after previous passive observer stopped; no heavy Lean process added; max 24h','Armed same single passive observer; only after exact split pilot0 fits, keep future 7 proof bodies on one physical owner ticket; no heavy process started; max 24h')
dest=d/'advance_one_true_696_family_at_a_time_and_fuse_only_on_actually_measured_split_pilot_without_creating_any_second_heavy_ticket.py'
if dest.exists():assert dest.read_text()==t
else:dest.write_text(t)
print(hashlib.sha256(t.encode()).hexdigest())
