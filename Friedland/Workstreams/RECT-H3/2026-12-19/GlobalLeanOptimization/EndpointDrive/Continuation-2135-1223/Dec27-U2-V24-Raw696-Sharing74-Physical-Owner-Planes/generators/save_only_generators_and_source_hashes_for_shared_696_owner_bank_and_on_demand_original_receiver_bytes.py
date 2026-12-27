from pathlib import Path as P
import json,hashlib,tarfile,io,os
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
gens=['create_one_shared_native_owner_table_and_write_the_six_exact_before_projection_equations_without_another_rank_elimination.py','make_the_one_requested_true_receiver_four_quotient_and_seventy_column_injection_from_its_unchanged_05_06_original_receipts.py','connect_two_genuine_receipts_to_receiver_both_injection_and_four_quotients_at_one_native_696_slot.py',P(__file__).name]
dat={'generators/'+n:(d/n).read_bytes()for n in gens}
out=[]
for pat in ['U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutable*','U2TheMatchedBeforeQuotientMatricesOnTheGenuine696TableReallyAre*','U2NativeReceiver0AtThe696OriginalPointsActual*','U2NativeReceiver0Original696ActualReceipt*','U2TheTrueNative696Receiver0OriginalPhysicalPackedProduct*','U2ActualSelectedReceiver0AtTheOriginal696MarkingHasAllSeventyIndependent*']:
 out+=list(x for x in q.glob(pat+'.lean')if not x.name.endswith('.audit.lean'))
assert len(out)==17,len(out)
dat['generated-source-sha256.json']=json.dumps({x.name:{'bytes':x.stat().st_size,'sha256':h(x.read_bytes())}for x in sorted(out)},indent=2).encode()
dat['original-inputs.json']=json.dumps({'scope':'Working generator backup, not an accepted #133, not full 518. Actual 6 post-quotient K accepted, 27-member source/object archive recorded below. All 74*74*7 native entries and 4*77*3 original sender values pinned by group before any subsequent foreign matrix equality. Template prior to any new full native rank pass. Upstream numerical fraction-free/echelon is not rerun.','inputArchive':'25dc9443f29fcc5004ffafc303039243d947d277ac0db23e6bf294b5ac055b39','inputGit':'302fcb45bb6b5ff473df7533a848d5fdc0e0a079','all180receiptIndex':'b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d','all180Git':'4ba75617bc8b4f6a0c573b6480296fa645ff3691','Ksix':'9587e35f5de4a7ebb2f00dac41babea3c415dc85fb70a7bc7983775b653a3df9','KsixGit':'749e6fb2dcc1fe9e7e0ecc21029538c02ac96439','separateProjectPhysicalSource':'5959422df57fb8ebc705bc0726c339164f853a2e6bdd6ea5c111fe3507f7ab70','regenerationOrderedCommands':['python generators/'+gens[0],'python generators/'+gens[1]+' 0','python generators/'+gens[2]+' 0'],'notes':'Place the generators in true696-seven-by74-original-F1009 alongside its candidate-202612270120 and all-four-real-physical-source-level-certificates parents. Only one receiver and current immutable sparse input are generated. '},indent=2).encode()
dat['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(dat.items())).encode()
name='H3-U2-Actual-696-Common-74-Owner-Plane-Table-and-First-Matched-Receiver05-06-Sources-From-Pinned-Raw-Generator-Only-Dec27.tar.xz';f=p/name
if not f.exists():
 with tarfile.open(f,'x:xz')as tf:
  for k,v in sorted(dat.items()):
   w=tarfile.TarInfo(k);w.size=len(v);tf.addfile(w,io.BytesIO(v))
with tarfile.open(f)as tf:assert all(tf.extractfile(k).read()==v for k,v in dat.items())
g=p/'git-actual696-source-for-matched-physical-receiver-0-and-shared74-native-plane';g.mkdir(exist_ok=True)
for k,v in dat.items():
 x=g/k;x.parent.mkdir(exist_ok=True,parents=True)
 if not x.exists():x.write_bytes(v)
 else:assert x.read_bytes()==v
if not(g/name).is_file():os.link(f,g/name)
print(name,f.stat().st_size,len(dat),len(out),h(f.read_bytes()))
