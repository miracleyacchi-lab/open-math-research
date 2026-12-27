"""Advance the one existing native-696 FIFO using already accepted precise suppliers.
Never launches Lean, a duplicate queue, an external request, or any new rank search.
Stop after a pause, constrained disk, first template mismatch, terminal assembly or
end of the bounded observer window. Persist the accepted case numbers."""
from pathlib import Path as P
import subprocess as S,sys,re,fcntl,os,hashlib,time,json,shutil
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected'
cfg=d/'original696-one-lane-heavy-queue.json';state=d/'actual-696-family-progress-with-no-extra-lean-process.tsv'
H=lambda b:hashlib.sha256(b).hexdigest()
def log(x):
 with state.open('a')as f:f.write(time.strftime('%Y-%m-%dT%H:%M:%S%z')+'\t'+x+'\n')
 print(x,flush=True)
def own(k):return f'U2TheActualBeforechosen696Owner{k}ConsumesItsGenuineGlobalAndTwoPolarEquationsWithItsStoredOriginal02And03UntilOnlyItsSevenIdenticalOriginalCoordinatesRemainDec27'
def snd(k):return f'U2EveryVectorInTheActualUnprojectedOriginalSender{k}KernelAtThe696TrueMarksIsTheLiteralThreeColumnChartAppliedToItsOwnLastThreeCoordinatesDec27'
def rec(k):return f'U2ActualSelectedReceiver{k}AtTheOriginal696MarkingHasAllSeventyIndependentColumnsInItsOwnNativeOwnerBankAndIsKilledByItsSameFourRealQuotientsDec27'
join='U2ExactlyTheTrueSeventyFourPhysicalOwnerForwardsFourFixedSenderPivotsAndThreeNativeReceiverReceiptsSufficeAtTheActualSparse696MarksForTheHistorical133AndOriginalGridDec27SplitR4'
target='U2AtTheOneActualOriginalSparse696MarkingAllSeventyFourTrueOwnerPlanesFourRealSenderKernelsAndThreeRealReceiverBanksGiveTheFullNative133AndUnconditionalCriticalGridFor14By55By630Dec27'
map0=d/'compact-owner-physical-source-replacement-map.json';extra=d/'compact-696-future-native-family-module-variants.json'
def variants():
 z=json.loads(map0.read_bytes())['currentUnissuedVariants']
 if extra.is_file():z.update(json.loads(extra.read_bytes()))
 return z
def passed(n):
 n=variants().get(n,n)
 l=p/'future-ordinary-units'/n
 if not all((l/(s+'.time')).is_file()and(l/(s+'.time')).read_bytes().strip().endswith(b'exit=0')for s in ['strict','audit','K']):return False
 if not(q/(n+'.olean')).is_file():return False
 assert H((q/(n+'.lean')).read_bytes())==json.loads((l/'source-inputs.json').read_bytes())['source_sha256']
 return True
def has(n):return any(t['name']==variants().get(n,n) for t in json.loads(cfg.read_bytes()))
def queue(groups):
 with(d/'queue-configuration-source-additions.lock').open('a')as f:
  fcntl.flock(f.fileno(),fcntl.LOCK_EX);old=cfg.read_bytes();a=json.loads(old);names={t['name']for t in a}
  mapping=variants();added={}
  for pattern,pr in groups:
   files=list(sorted(x for x in q.glob(pattern+'.lean') if not x.name.endswith('.audit.lean')));assert files,pattern
   for x in files:
    src=x.read_text();new=mapping.get(x.stem,x.stem+'CW2')
    if new in names:continue
    updated='\n'.join('import '+mapping.get(z[7:],z[7:]) if z.startswith('import ')else z for z in src.split('\n'))
    sf=q/(new+'.lean')
    if sf.exists():assert sf.read_text()==updated,sf
    else:sf.write_text(updated)
    deps=[y for y in re.findall(r'^import (\w+)$',updated,re.M)if y.startswith('U2')]
    assert all(y in names or (q/(y+'.olean')).is_file()for y in deps),[x,deps]
    a.append(dict(priority=pr,action='warm',name=new,requires=deps));names.add(new)
    mapping[x.stem]=new;added[x.stem]=new
  prev=json.loads(extra.read_bytes()) if extra.is_file()else {};prev.update(added)
  tm=extra.with_suffix('.next-'+str(os.getpid()));tm.write_text(json.dumps(prev,indent=2)+'\n');tm.replace(extra)
  snap=d/'immutable-queue-snapshots'/(H(old)+'.json')
  if not snap.exists():snap.write_bytes(old)
  tmp=cfg.with_suffix('.family-'+str(os.getpid()));tmp.write_text(json.dumps(a,indent=2)+'\n');tmp.replace(cfg)
import importlib.util
bundle_spec=importlib.util.spec_from_file_location('native_696_single_fusion',d/'fuse_only_future_original_696_owner_receipts_after_the_first_true_split_owner_passes_all_three_stages_under_budget.py')
bundle=importlib.util.module_from_spec(bundle_spec);bundle_spec.loader.exec_module(bundle)
fusion_records=d/'future-only-physical-owner-fusion-records'
def fuse_alias(orig,n):
 with(d/'queue-configuration-source-additions.lock').open('a')as f:
  fcntl.flock(f.fileno(),fcntl.LOCK_EX);old=extra.read_bytes()if extra.is_file()else b'{}';v=json.loads(old)
  assert n in v and v[n]in {x['name'] for x in json.loads(cfg.read_bytes())}
  v[orig]=v[n];dst=extra.with_suffix('.bounded-fused-'+str(os.getpid()));dst.write_text(json.dumps(v,indent=2)+'\n');dst.replace(extra)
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
  if not never.exists():never.write_text('Only the unused split variant may follow; no repeat of fused timeout.\n')
  with(d/'queue-configuration-source-additions.lock').open('a')as lock:
   fcntl.flock(lock.fileno(),fcntl.LOCK_EX);vv=json.loads(extra.read_bytes())
   if vv.get(own(i))==n:
    del vv[own(i)];tmp=extra.with_suffix('.unfuse-'+str(os.getpid()));tmp.write_text(json.dumps(vv,indent=2)+'\n');tmp.replace(extra)
  queue([(f'U2Actual696Owner{i}OnlyIts286Genuine*Dec27',35),(f'U2ActualSparse696OriginalOwner{i}Native286AndRow03Paired*Dec27',36),(own(i),37)])
  mark.write_text('Unissued split checked for unique inputs; fused source preserved.\n');log('Distinct split of failed owner fusion '+str(i)+'; not same retry')
def generate(i,kind):
 if kind=='owner':
  assert passed(own(i-1))
  if not all((q/(m+'.lean')).exists()for m in bundle.family(i)):
   S.run([sys.executable,str(d/'produce_one_owner_only_native_286_term_marked_polars_and_its_one_67dim_original_reduction_without_duplicate_dense_phase02_or_any_change_of_coordinate.py'),str(i)],check=True)
  record=fusion_records/('Owner'+str(i)+'.json');ready=None if (fusion_records/('never-fuse-again-owner-'+str(i))).exists() else bundle.emit(i)
  if ready:
   n,meta=ready;meta['bundle']=n;meta['pilot']=bundle.pilot();fusion_records.mkdir(exist_ok=True);raw=(json.dumps(meta,indent=2)+'\n').encode()
   if record.exists():assert record.read_bytes()==raw
   else:record.write_bytes(raw)
   queue([(n,36)]);fuse_alias(own(i),n);log('Same exact original owner '+str(i)+'; seven unchanged bodies fused after actual fit of pilot0, one upcoming ticket instead of seven')
  else:queue([(f'U2Actual696Owner{i}OnlyIts286Genuine*Dec27',35),(f'U2ActualSparse696OriginalOwner{i}Native286AndRow03Paired*Dec27',36),(own(i),37)])
 elif kind=='sender':
  S.run([sys.executable,str(d/'restore_one_requested_genuine_three_dimensional_696_sender_from_the_exact_original_04_row_reduction_and_shared_native_owner_table_without_a_second_elimination.py'),str(i)],check=True)
  queue([(f'U2OriginalNative696Sender{i}BeforeAnyReceiver*Dec27',35),(f'U2Native696GenuineSender{i}Original04*Dec27',36),(snd(i),37)])
 else:
  for n in ['make_the_one_requested_true_receiver_four_quotient_and_seventy_column_injection_from_its_unchanged_05_06_original_receipts.py','connect_two_genuine_receipts_to_receiver_both_injection_and_four_quotients_at_one_native_696_slot.py']:
   S.run([sys.executable,str(d/n),str(i)],check=True)
  queue([(f'U2NativeReceiver{i}AtThe696OriginalPointsActual*Dec27',35),(f'U2NativeReceiver{i}Original696ActualReceipt*Dec27',36),(f'U2TheTrueNative696Receiver{i}OriginalPhysicalPackedProduct*Dec27',37),(rec(i),38)])
def final():
 assert all(passed(x) for x in [join]+[own(k)for k in range(74)]+[snd(k)for k in range(4)]+[rec(k)for k in range(3)])
 n='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27'
 parents=[join]+[own(k)for k in range(74)]+[snd(k)for k in range(4)]+[rec(k)for k in range(3)]
 t=''.join('import '+m+'\n'for m in parents)+'namespace '+n+'\nopen RectangularH3.Gale\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 12000\n'
 t+='''theorem the_original_native_seven_by_seventyfour_floor_at_the_same_696_marks_really_gives_the_old_effective_hit_and_the_unconditional_expected_grid_on_fourteen_by_fiftyfive_by_sixhundredthirty_dec27:
 RawFieldDirect2135 mark coefficient headX headY ∧ effectiveFloorRawPeriodHit560185 14 55 630 ∧ GridSpan 14 55 630 696:=by
 apply the_seventyfour_original_forward_polar_presentations_four_explicit_sender_pivots_and_three_pinned_genuine_receiver_proofs_at_the_identical_696_mark_point_suffice_for_the_native_period_and_critical_grid_dec27
'''
 for count,prefix in [(74,own),(4,snd),(3,rec)]:
  t+=' · intro i\n   rcases i with ⟨i,hi⟩\n'
  for k in range(count):
   nam=re.findall(r'^theorem (\w+)',(q/(prefix(k)+'.lean')).read_text(),re.M)[-1]
   t+=f'   by_cases e{k}:i={k}\n   · subst i;exact {nam}\n'
  t+='   omega\n'
 t+='end '+n+'\n';f=q/(target+'.lean')
 if f.exists():assert f.read_text()==t
 else:f.write_text(t)
 queue([(target,40)])
def step():
 if(d/'pause-future-actual-696-checks').is_file()or (p/'hold-new-U2-checks-until-U5-U4').is_file():return 'paused'
 if shutil.disk_usage(d).free<800*(1<<20):return 'lowdisk'
 recover_unstarted_split_on_new_physical_fusion_diagnostic()
 for order,kind,get in [([3,0,1,2],'sender',snd),([0,1,2],'receiver',rec),(list(range(74)),'owner',own)]:
  for k in range(1,len(order)):
   if not passed(get(order[k-1])):break
   if not has(get(order[k])):generate(order[k],kind);log('Enqueued single '+kind+' '+str(order[k])+' after exact K of '+get(order[k-1]))
 if all(passed(x)for x in [join]+[own(k)for k in range(74)]+[snd(k)for k in range(4)]+[rec(k)for k in range(3)]):
  if not has(target):final();log('All physical suppliers passed; new terminal source queued, not yet an accepted 133 or Grid')
  return 'all-suppliers'
 return 'wait'
if '--watch' not in sys.argv:print(step());sys.exit()
with(d/'one-native-696-passive-family-claim.lock').open('a')as lk:
 try:fcntl.flock(lk.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
 except BlockingIOError:sys.exit('another passive observer already armed')
 end=time.monotonic()+24*3600;log('Armed same single passive observer; only after exact split pilot0 fits, keep future 7 proof bodies on one physical owner ticket; no heavy process started; max 24h')
 while time.monotonic()<end:
  r=step()
  if r!='wait':log('Stop: '+r+'; no duplicate verification');break
  time.sleep(20)
 else:log('Observer window expired; existing FIFO evidence is preserved. Check actual evidence before a new observation.')
