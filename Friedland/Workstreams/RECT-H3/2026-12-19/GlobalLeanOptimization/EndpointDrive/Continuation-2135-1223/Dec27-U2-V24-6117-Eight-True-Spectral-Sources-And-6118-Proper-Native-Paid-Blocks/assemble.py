from pathlib import Path as P
import fcntl,json,os,hashlib,tarfile,io
d=P(__file__).parent;p=d.parent;s=p/'selected';local='U2AtAnySubsetOfTheOriginalRankListOnlyTheTruePrivateSenderSurvivorsAndItsOwnSharedQuotientsAreNeededForOnePhysicalGaleBlockBeforeIndependentBlocksAreJoinedDec27';assembly='U2AnyGenuineMixedSenderDensityHasOnlyItsLeastExactRationalComponentAndOneTrueTerminalRemainderPlusOrdinaryRowsBeforeTheOriginalCriticalGridIsObtainedDec27';n='U2ARealLocalOriginalBeforemarkedPaper6118RowBlockIsAnUnstructuredTruePeriodGroupOfExactlyTheClaimedNumberOfNativeRowsAndOldOriginalMarksDec27';h=lambda b:hashlib.sha256(b).hexdigest()
def put(x,b):
 if x.exists():assert x.read_bytes()==b,x
 else:x.write_bytes(b)
src=(s/(local+'.lean')).read_text();t=src[:src.index('private theorem ')].replace('import ','import M2PairOfTruePeriodGrids6592135V2\nimport ',1).replace(src.splitlines()[0][7:],local)
t+='''/-- Convert an actual block without selecting a new configuration, row or
slot order, retaining every single nodal equation at all r original marks. -/
theorem u2_reindexing_one_actual_part_at_the_full_original_mark_roster_changes_neither_its_owner_equations_nor_its_true_period_cardinalities_dec27
 {a b r:ℕ}{S J:Type}[Fintype S][Fintype J](slots:S↪Fin r)(G:J→S→ℂ)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(h:GaleDirect slots G px py):
 M2TruePeriodGroup6592135 a b r (Fintype.card J) (Fintype.card S):=by
 classical
 let u:=Fintype.equivFin S
 let v:=Fintype.equivFin J
 let e:=u.symm.toEmbedding.trans slots
 let C:Fin (Fintype.card J)→Fin (Fintype.card S)→ℂ:=fun k i=>G (v.symm k) (u.symm i)
 refine ⟨e,C,px,py,?_⟩
 intro F marks row z
 have hit:=h (fun i=>F (u i)) (fun i=>by simpa only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using marks (u i)) (by
   intro k j i
   have target : (∑z:Fin (Fintype.card S),G k (u.symm z)*F z j i)=0:=by
     simpa only [C,Equiv.symm_apply_apply] using row (v k) j i
   simpa only [Equiv.symm_apply_apply] using (u.sum_comp (fun z=>G k (u.symm z)*F z j i)).trans target)
 simpa only [Equiv.apply_symm_apply] using hit (u.symm z)
'''
a=src.index('theorem u2_the_real_local_paper');b=src.index(':=by\n classical\n intro V U D Z',a);statement=src[a:b]
theorem='u2_all_genuine_physical_paper_6118_conditions_on_just_a_proper_subset_supply_the_old_unequal_group_assembly_at_the_exact_counts_of_those_shared_private_and_sender_marks_dec27'
statement=statement.replace('u2_the_real_local_paper_6118_mixed_block_of_any_size_on_a_proper_subset_of_the_existing_rank_roster_is_an_actual_gale_direct_supplier_dec27',theorem)
assert '→∃G:'in statement;statement=statement[:statement.index('→∃G:')]+'→\n M2TruePeriodGroup6592135 a b r (Fintype.card X+(Fintype.card X*Fintype.card P+Fintype.card Y))\n   (Fintype.card X*Fintype.card I+(Fintype.card X*Fintype.card P+Fintype.card Y)*Fintype.card J)'
t+='\n'+statement+''':=by
 classical
 intro V U D Z direct budget good
 obtain ⟨G,hg⟩:=u2_the_real_local_paper_6118_mixed_block_of_any_size_on_a_proper_subset_of_the_existing_rank_roster_is_an_actual_gale_direct_supplier_dec27 slots px py w direct budget good
 simpa only [Fintype.card_sum,Fintype.card_prod] using
   u2_reindexing_one_actual_part_at_the_full_original_mark_roster_changes_neither_its_owner_equations_nor_its_true_period_cardinalities_dec27 slots G px py hg
end
end RectangularH3.Gale
'''
put(s/(n+'.lean'),t.encode());assert(s/(assembly+'.lean')).is_file()
queue=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as l:
 fcntl.flock(l,fcntl.LOCK_EX);raw=queue.read_bytes();items=json.loads(raw);adds=[dict(name=n,action='warm',requires=[local],priority=12.22),dict(name=assembly,action='warm',requires=[],priority=12.2)]
 assert not{z['name']for z in items}&{z['name']for z in adds}
 put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw);temp=queue.with_suffix('.least-component-and-native-last');temp.write_text(json.dumps(items+adds,indent=2)+'\n');temp.replace(queue)
idx=d/'6117-true-local-to-global-minor-and-regular-physical-L8-original-layer-source-index-not-K.json';v=json.loads(idx.read_bytes());record={k:v['modules'][k]['actual_source']for k in v['modules']};record.update({m:h((s/(m+'.lean')).read_bytes())for m in [local,n,assembly]})
data={'source-index.json':idx.read_bytes(),'restore-and-admit-original-6117.py':(d/'restore_eight_real_original_6117_projective_and_remote_spectral_steps_with_compact_filename_for_the_one_true_root_R2.py').read_bytes(),'produce-actual-local-6118.py':(d/'produce_one_partial_original_genuine_mixed_rank_block_for_any_correct_subset_of_marks_and_only_its_true_dimensions_and_shared_fourteens_6118.py').read_bytes(),'original-physical-local-scope.json':(d/'reusable-original-6118-proper-native-block-with-all-r-marks-not-a-local-format-or-new-grid-yet.json').read_bytes(),'assemble.py':P(__file__).read_bytes()}
for m,sha in record.items():
 b=(s/(m+'.lean')).read_bytes();assert h(b)==sha;data['sources/'+m+'.lean']=b
data['scope-and-restore.txt']=b"Sources only. No new mathematical acceptance recorded here. No full offline claims. Use 11 source SHA plus 15 previous 6117 direct-parent pins from source-index.json. Root on 3df14c8d, U2 fields unchanged. Local mixed block on original r marks always gives only GaleDirect on its actual subset. Old variable-period theorem combines fully paid genuine unstructured groups. If v*t=u*s, then q=floor(x/v), j=x mod v, and k=ceil(j*t/s) require at most y shared rows when x*t<=y*s. Only q copies of the same v-sender/u-receiver true bank, one j-sender/k-receiver bank and z=y-qu-k ordinary rows. For (a,b,c;r)=(14,55,630;696), x=36,y=30,s=4,t=3,m=10,p=0,v=4,u=3 => 9 native 7-row/74-column banks and 3 native 1-row/10-column ones. This does NOT accept the physical 696 bank/old #133 or advance the official root. V24 SHA786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7. After readback, compile only unmet dependencies once under the shared FIFO and independently check axioms then kernel.\n"
data['SHA256SUMS']=''.join(h(b)+'  '+k+'\n'for k,b in sorted(data.items())).encode();arc=p/'H3-U2-Original-6117-Eight-Full-Spectral-And-Projective-Source-Pins-With-6118-Genuine-Proper-Local-Components-And-Exact-Shared-Remainder-Budget-PreK-Dec27.tar.xz'
if not arc.exists():
 with tarfile.open(arc,'x:xz')as tar:
  for k,b in sorted(data.items()):i=tarfile.TarInfo(k);i.size=len(b);tar.addfile(i,io.BytesIO(b))
with tarfile.open(arc)as tar:assert all(tar.extractfile(k).read()==b for k,b in data.items())
g=p/'git-6117-real-eight-pinned-common-spectrum-and-original-6118-components-Euclidean-budget';g.mkdir(exist_ok=True)
for k,b in data.items():
 f=g/k;f.parent.mkdir(parents=True,exist_ok=True);put(f,b)
if not(g/arc.name).exists():os.link(arc,g/arc.name)
print('source only',len(record),len(data),arc.stat().st_size,h(arc.read_bytes()))
