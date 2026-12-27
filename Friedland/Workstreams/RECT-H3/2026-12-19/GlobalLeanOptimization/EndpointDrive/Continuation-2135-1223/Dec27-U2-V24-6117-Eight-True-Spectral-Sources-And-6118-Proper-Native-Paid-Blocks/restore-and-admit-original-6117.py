from pathlib import Path as P
import json,fcntl,re,os,hashlib
d=P(__file__).parent;p=d.parent;s=p/'selected';ds=[s,p/'original-physical-transport-2621',p/'joint-chart-no-private-r2']
seen={};H=lambda b:hashlib.sha256(b).hexdigest();base=p.parent/'restored-h3-1227';std=[P(x)for x in (p.parent/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':')];places=[s,p/'true-twelve-originals',p/'cold-joint',*std]
def put(q,b):
 if q.exists():assert q.read_bytes()==b,q
 else:q.write_bytes(b)
def match(pat):
 hits={f.name for h in ds for f in h.glob(pat+'.lean') if not f.name.endswith('.audit.lean')};assert len(hits)==1,(pat,hits);n=next(iter(hits));v=[h/n for h in ds if(h/n).is_file()];assert len({H(f.read_bytes())for f in v})==1
 return n[:-5],v[0].read_text()
pats=['U2TheTrueReceiverGeometryOfTheOriginalUnroundedProjectiveSenderCanBeTransported*Dec26','U2EveryFiniteOriginalIndependentJointMarkArrayCanBeRelabelled*Dec26','U2EveryPhysicalLocalReceiverPatchDefinedOverTheSameOriginalFiniteData*Dec27','U2TheSameGenericPhysicalMarkTableAcceptsAllLocalDedicated*Dec27','U2TheV24TrueNonzeroProjectiveSimultaneousPrivateAndAdditionalFailureTest*Dec26','U2TheActualOriginalReceiverAndProjectiveSenderColumnMinorDeterminantsFromOneRealRationalPivot*Dec27','U2TheFiniteComplexCoefficientsOfOriginalGlobalOwnerAndAdjugate*Dec27','U2TheActualRegularSpectrumOfEveryOriginalSmallChartRawL*NonreservedLocalWitnessR2']
add=[];records={}
for idx,pat in enumerate(pats):
 n,raw=match(pat);t='\n'.join('import '+seen.get(line[7:],line[7:])if line.startswith('import ') else line for line in raw.split('\n'));new=n
 if idx==5:
  assert all(not(m/'Mathlib/Topology/Algebra/MvPolynomial.olean').exists()for m in places)
  t=t.replace('import Mathlib.Topology.Algebra.MvPolynomial\n','import Mathlib.Topology.Algebra.Ring.Basic\n').replace('MvPolynomial.continuous_eval ((P j g)','u2_polynomial_evaluation_at_the_common_raw_mark_and_sender_coordinates_is_continuous_6117 ((P j g)')
  t=t.replace('noncomputable section\n','''noncomputable section
private theorem u2_polynomial_evaluation_at_the_common_raw_mark_and_sender_coordinates_is_continuous_6117
    {S : Type*} (p : MvPolynomial S ℂ) : Continuous fun z : S → ℂ => eval z p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : S → ℂ => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (continuous_apply i)
''',1)
 if t!=raw:new=(n+'OriginalSmallTopologyCacheR3') if idx!=7 else 'U2AllGenuineUnroundedMarkedFourteensAndEveryOriginalFullRegularSpectrumReturnToOnePhysicalRawLAfterLocalSourceSelectionDec27R3'
 assert len(new.encode())+len('.audit.lean')<=255
 seen[n]=new
 put(s/(new+'.lean'),t.encode())
 imports=re.findall(r'^import (\S+)',t,re.M);deps=[m for m in imports if m in seen.values()];ext={}
 for m in imports:
  if m in deps:continue
  k=m.replace('.','/')+'.olean';o=next(l/k for l in places if(l/k).exists());ext[m]=H(o.read_bytes())
 for log in [p/'checks-27'/(new+'.strict.time'),p/'future-ordinary-units'/new/'strict.time']:
  assert not log.exists(),(log,'do not revisit an identical attempt')
 records[new]={'original':n,'original_source':H(raw.encode()),'actual_source':H(t.encode()),'physical_existing_parents':ext,'required_original_chain':deps}
 add.append(dict(name=new,priority=13.65+idx*.025,action='warm',requires=deps))
j=d/'original696-one-lane-heavy-queue.json'
with (d/'queue-configuration-source-additions.lock').open('a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX);old=j.read_bytes();q=json.loads(old);have={i['name']for i in q}
 assert not have.intersection(t['name']for t in add),'already configured'
 q.extend(add);put(d/'immutable-queue-snapshots'/(H(old)+'.json'),old);temp=j.with_suffix('.true-spectral-projective');temp.write_text(json.dumps(q,indent=2)+'\n');temp.replace(j)
report={'paper_page':'V24 6.117, independently obtain one common L with all local projective minors and regular eigenbases and anchors, before fixed r marks','paper_sha':'786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7','verified_by_this_source_record':0,'modules':records,'input_constraint':'Separate genuine local successful spectral/projective witnesses are still needed; this layer proves the field orbit, finite compact projectivization and transport only. Do not claim new H3 cut or full U2.','unneeded_cache':'Mathlib.Topology.Algebra.MvPolynomial (only continuous evaluation); proved in private helper by polynomial induction, imports already available and pinned.'}
put(d/'6117-true-local-to-global-minor-and-regular-physical-L8-original-layer-source-index-not-K.json',(json.dumps(report,indent=2)+'\n').encode());print(len(add),sum(len(v['physical_existing_parents'])for v in records.values()),seen[pats[-1]]if pats[-1]in seen else add[-1]['name'])
