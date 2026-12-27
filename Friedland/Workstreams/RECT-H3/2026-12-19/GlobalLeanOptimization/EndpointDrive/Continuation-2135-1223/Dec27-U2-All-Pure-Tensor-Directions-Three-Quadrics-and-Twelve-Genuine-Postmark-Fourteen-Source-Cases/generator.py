from pathlib import Path as P
import hashlib,json,fcntl,tarfile,io,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
n0='U2AtAnyGenuineMarkedSenderAndReceiverTwoFreeCoordinatesAndThreeActualTwoByTwoMinorsExcludeEveryNonzeroProjectivePairOverTheWholeFieldWithoutEnumeratingOneDirectionDec27';span0='U2TheTruePhysicalEntireSharedReceiverQuotientIsAlwaysSpannedByTheComponentsOfEveryNonzeroActualSenderOnceItsOriginalFlatteningHasNoDecomposableKernelDec27';span=span0+'PinnedStdBasisR2';put(s/(span+'.lean'),(s/(span0+'.lean')).read_text().replace('Finset.pi_eq_sum_univ\' v','pi_eq_sum_univ\' v').encode())
top=next(f.stem for f in s.glob('U2TheActualOriginalSparse696MarkTable*ExactFinCastR2.lean')if '.audit.'not in f.name)
peer=next(s.glob('U2EveryNativeOriginalOwnerAtThe696Marks*CompactRowWordsR2.lean')).stem
before=next(s.glob('U2TheOriginalThreeTrueFourBySeventyFourReceiverQuotientsAtThe696MarksSeeExactlyFourInitialPhysicalImagesWithOneSharedLastOwnerSlotNative63Dec27.lean')).stem
D=d/'true-6117-projective-whole-four-senders-by-three-receivers-physical-witnesses';manifest=json.loads((D/'manifest.json').read_text());names=[n0,span];table=[];dags={n0:[],span:[n0]};pri={n0:9.84,span:9.87};modbase='U2TheTrueOriginalMarkedSevenOwnerMatricesOnEachOfTheTwelveAt696PayTheFullPostmarkFourteenNotJustAChosenSlopeAtSender'
def words(L):
 return '#['+','.join('0x'+format(sum(int(x)<<(10*i)for i,x in enumerate(row)),'x')for row in L)+']'
for sr in [1,3,5,6]:
 for rr in [0,2,4]:
  inp=D/('source-pair-%d-%d.json'%(sr,rr));j=json.loads(inp.read_bytes());key='S%dR%d'%(sr,rr)
  n=modbase+str(sr)+'AndReceiver'+str(rr)+'Dec27';names.append(n);dags[n]=[span];pri[n]=9.91 if (sr,rr)==(1,0) else 16.7
  av='';term=[]
  for idx,arr in [('F',j['F11x12']),('L',j['left-coordinate-reduction12x11']),('C',j['two-kernel-matrices-columns-12x2']),('H',j['left-three-quadrics'])]:
   av+='private def small'+idx+'Rows:Array Nat:='+words(arr)+'\n'
  f0,f1=[(a//3,a%3)for a in j['free-flat-slots']]
  for col in range(4):
   t=[a[col]for a in j['minor-rows-0,1-and-columns-2,3']];term.append('!['+','.join(map(str,t))+']')
  av+=f'''private def dig (q:Array Nat) (i j:Nat):K:=((q[i]!.shiftRight (10*j)%1024:ℕ):K)
def actualFlat:Matrix (Fin 11) (Fin 4×Fin 3) K:=fun i j=>dig smallFRows i.val (3*j.1.val+j.2.val)
private def leftCoord:Matrix (Fin 4×Fin 3) (Fin 11) K:=fun j i=>dig smallLRows (3*j.1.val+j.2.val) i.val
private def u v: (Fin 4×Fin 3)→K := fun j=>dig smallCRows (3*j.1.val+j.2.val) 0
'''
  av=av.replace('private def u v:','private def u:');av+='private def v: (Fin 4×Fin 3)→K := fun j=>dig smallCRows (3*j.1.val+j.2.val) 1\n'
  av+=f'''private def f:Fin 4×Fin 3:=({f0[0]},{f0[1]})
private def g:Fin 4×Fin 3:=({f1[0]},{f1[1]})
private def a:Fin 3→Fin 4:={term[0]}
private def b:Fin 3→Fin 4:={term[1]}
private def c:Fin 3→Fin 3:={term[2]}
private def e:Fin 3→Fin 3:={term[3]}
private def Y:Matrix (Fin 3)(Fin 3)K:=fun i j=>dig smallHRows i.val j.val
private def tri:Matrix (Fin 3)(Fin 3)K:=fun k=>![
 u (a k,c k)*u (b k,e k)-u (a k,e k)*u (b k,c k),
 u (a k,c k)*v (b k,e k)+v (a k,c k)*u (b k,e k)-u (a k,e k)*v (b k,c k)-v (a k,e k)*u (b k,c k),
 v (a k,c k)*v (b k,e k)-v (a k,e k)*v (b k,c k)]
/-- This check certifies the given small numerical flattening over F1009,
not its still separately verified identification with the three original
matrix factors Q, owner seven-plane, and sender kernel coordinates. -/
theorem every_original_sender_direction_has_four_dimensional_range_on_this_specified_eleven_block_table :
 ∀z:Fin 3→K,z≠0→Submodule.span K (Set.range (fun i:Fin 11=>fun t:Fin 4=>∑b':Fin 3,actualFlat i (t,b')*z b'))=⊤:=by
 apply (all_marked_original_sender_components_span_the_whole_shared_receiver_iff_the_physical_flattening_kills_no_nonzero_decomposable_pair actualFlat).mpr
 have red:∀i j,ZMod.val ((leftCoord*actualFlat) i j + (if j=f then u i else 0) + (if j=g then v i else 0))=ZMod.val (if i=j then (1:K) else 0):=by decide +kernel
 have q:∀i j,ZMod.val ((Y*tri) i j)=ZMod.val ((1:Matrix (Fin 3)(Fin 3)K) i j):=by decide +kernel
 apply no_original_pure_nonzero_pair_of_full_three_quadrics_on_the_whole_true_two_coordinate_kernel actualFlat leftCoord u v f g
   (fun i j=>ZMod.val_injective 1009 (red i j)) a b c e Y
 exact Matrix.ext fun i j=>ZMod.val_injective 1009 (q i j)
'''
  header='import '+span+'\nimport '+top+'\nnamespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.'+key+'\nopen Matrix RectangularH3.Gale.OriginalPureTwoDec27\nopen scoped BigOperators\nset_option maxHeartbeats 7500000\nset_option maxRecDepth 24000\n';put(s/(n+'.lean'),(header+av+'end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.'+key+'\n').encode());table.append({'module':n,'numeric-pair-source':h(inp.read_bytes()),'sender':sr,'receiver':rr})
# Only the first strictly identical numerical family is a pilot. Do not enter
# the other 11 until its exact frontend/audit/K passes, or repeat any failed path.
Q=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=Q.read_bytes();items=json.loads(raw);assert not {u['name']for u in items}&set(names)
 add=[]
 for i,n in enumerate(names):add.append({'name':n,'action':'warm','priority':pri[n],'requires':list(dict.fromkeys(dags[n]+([names[2]]if i>=3 else [])))})
 put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw);tmp=Q.with_suffix('.three-quadrics-pilot-and-one-FIFO');tmp.write_text(json.dumps(items+add,indent=2)+'\n');tmp.replace(Q)
paths=list(dict.fromkeys([s,p/'actual-clipped-14319',p/'cold-joint',*map(P,(p.parent/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':'))]));rec={}
for n in names:
 f=s/(n+'.lean');deps=[l[7:]for l in f.read_text().splitlines()if l.startswith('import ')];old={}
 for k in deps:
  if k not in names:
   rel=k.replace('.','/')+'.olean';obj=next(x/rel for x in paths if (x/rel).is_file());old[k]=h(obj.read_bytes())
 rec[n]={'source':h(f.read_bytes()),'fixed-external-imports':old,'needs':dags[n]}
j=d/'true-6117-twelve-flat-rank-two-geometric-soundness-and-physical-numeric-case-sources-with-fixed-origin.json';put(j,(json.dumps({'producer-source-of-actual-raw-factors':h((D/'manifest.json').read_bytes()),'cases':table,'modules':rec},indent=2)+'\n').encode())
data={'original-cases-and-dependency-SHAs.json':j.read_bytes(),'generator.py':P(__file__).read_bytes(),'NOTES.txt':b'14 sources. Arbitrary field algebraic soundness and a separate theorem turning absence of nonzero pure kernel tensors into the true all-direction shared range. Original artifact 7b6dc34d... contains all physical beforemarked input hashes, 12 flattenings and all equations. Small original matrices have two coordinate certificate, three independent selected 2 by 2 minors. Only 1 numerical pilot can run before independent K releases its 11 siblings; equality with Q @ owner-plane @ sender-kernel is a separate obligation, not claimed here. No H3 closure or cut.\n'}
for n in names:data['source/'+n+'.lean']=(s/(n+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode();a=p/'H3-U2-Original-6117-Arbitrary-Field-Excludes-Every-Pure-Tensor-in-the-True-Two-Dimensional-Kernel-and-12-Finite-Physical-Cases-Source-Only-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(data.items()):z=tarfile.TarInfo(k);z.size=len(v);tf.addfile(z,io.BytesIO(v))
g=p/'git-u2-actual-three-physical-quadrics-genuine-direction-and-twelve-cases';g.mkdir(exist_ok=True)
for k,v in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in data.items())
print(len(names),len(data),a.stat().st_size,h(a.read_bytes()))
