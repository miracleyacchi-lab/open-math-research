from pathlib import Path as P
import numpy as np,json,hashlib,re,os,fcntl
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';s=d/'candidate-202612270120';H=lambda b:hashlib.sha256(b).hexdigest()
old='U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27';new=old+'CompactRowWordsR2'
b=q/(old+'.lean');src=b.read_text();wall=(p/'future-ordinary-units'/old/'strict.time').read_text();assert 'exit=124'in wall and not(q/(old+'.olean')).is_file()
raw=[np.load(s/'planes.npy').astype('int64'),np.stack([np.load(s/f'senderZ{i}.npy').astype('int64')for i in [1,3,5,6]])]
assert raw[0].shape==(74,74,7)and raw[1].shape==(4,77,3)
def wr(f,b):
 if f.exists():assert f.read_bytes()==b,f
 else:f.write_bytes(b)
def aa(n,A):return 'def '+n+':Array Nat:=#[\n'+',\n'.join('0x'+format(v,'x')for v in A)+']\n'
t=src.split('def oneOwner74SevenPlaneWords')[0];nval=[]
for v,(a,n) in enumerate([('oneOwner74SevenPlaneWords','originalPhysical74OwnerWords696'),('oneSenderBefore74ThreeWord','originalPhysical4SenderWords696')]):
 oldHex=re.search(r'def '+a+r' : Array Nat:=#\[(.*?)\]',src,re.S)[1]
 ow=[int(w.strip(),0)for w in oldHex.split(',')];A=raw[v];flat=list(map(int,A.flat));assert all(((ow[i//16]>>(10*(i%16)))&1023)==x for i,x in enumerate(flat))
 nw=[sum(int(z)<<(10*j)for j,z in enumerate(A[k].flat)) for k in range(len(A))]
 size=A.shape[1]*A.shape[2];assert all(((nw[i//size]>>(10*(i%size)))&1023)==x for i,x in enumerate(flat));t+=aa(n,nw);nval+=flat
t+='''
def originalPhysicalOwnerRowWord696(o:Fin 74)(j:Fin 74):Nat:=(originalPhysical74OwnerWords696[o.val]!/(1024^(7*j.val)))%(1024^7)
def originalPhysicalSenderRowWord696(z:Fin 4)(i:Fin 77):Nat:=(originalPhysical4SenderWords696[z.val]!/(1024^(3*i.val)))%(1024^3)
def originalPhysicalCellOfWord696(w k:Nat):Nat:=(w/(1024^k))%1024
def ownerTruePlane696(o:Fin 74):Matrix (Fin 74) (Fin 7) K:=fun j h=>(originalPhysicalCellOfWord696 (originalPhysicalOwnerRowWord696 o j) h.val:K)
def fullSenderKernelThree696(z:Fin 4):Matrix (Fin 77) (Fin 3) K:=fun i h=>(originalPhysicalCellOfWord696 (originalPhysicalSenderRowWord696 z i) h.val:K)
'''
t+=src[src.index('def sharedFreeSeven696'):src.index('theorem each_selected_native_owner_basis')]
t+='''theorem each_selected_native_owner_basis_from_the_same_original_696_point_set_has_its_seven_own_coordinate_slots_as_an_exact_identity_dec27:
 ∀(o:Fin 74)(i k:Fin 7),ZMod.val (ownerTruePlane696 o (sharedFreeSeven696 i) k)=(if i=k then 1 else 0):=by
 have whole:∀(o:Fin 74)(i:Fin 7),originalPhysicalOwnerRowWord696 o (sharedFreeSeven696 i)=1024^i.val:=by decide +kernel
 have unit:∀(i k:Fin 7),originalPhysicalCellOfWord696 (1024^i.val) k.val=if i=k then 1 else 0:=by decide +kernel
 intro o i k
 change ZMod.val ((originalPhysicalCellOfWord696 (originalPhysicalOwnerRowWord696 o (sharedFreeSeven696 i)) k.val:Nat):K)=_
 rw [whole,unit];split <;>rfl

theorem each_of_the_four_native_senders_uses_its_own_last_three_Gale_coordinates_as_the_actual_coordinate_vector_on_its_three_kernel_parameters_dec27:
 ∀(j:Fin 4)(i k:Fin 3),ZMod.val (fullSenderKernelThree696 j (⟨74+i.val,by omega⟩) k)=(if i=k then 1 else 0):=by
 have whole:∀(o:Fin 4)(i:Fin 3),originalPhysicalSenderRowWord696 o (⟨74+i.val,by omega⟩)=1024^i.val:=by decide +kernel
 have unit:∀(i k:Fin 3),originalPhysicalCellOfWord696 (1024^i.val) k.val=if i=k then 1 else 0:=by decide +kernel
 intro o i k
 change ZMod.val ((originalPhysicalCellOfWord696 (originalPhysicalSenderRowWord696 o (⟨74+i.val,by omega⟩)) k.val:Nat):K)=_
 rw [whole,unit];split <;>rfl
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
'''
wr(q/(new+'.lean'),t.encode())
cfg=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk.fileno(),fcntl.LOCK_EX);previous=cfg.read_bytes();items=json.loads(previous);mods=[x['name']for x in items if x['action']=='warm'];ref={old:new}
 # Fix the current unissued consumers; exact mathematical declarations are identical except the internal table representation.
 changed=True
 while changed:
  changed=False
  for n in mods:
   if n in ref:continue
   sf=q/(n+'.lean');v=sf.read_text();imports=re.findall(r'^import (\w+)$',v,re.M)
   if any(x in ref for x in imports):
    assert not(q/(n+'.olean')).exists()and not(p/'future-ordinary-units'/n/'strict.time').exists(),('do not regenerate an accepted or already issued source',n)
    ref[n]=n+'CW2';changed=True
 for n,m in ref.items():
  if n==old:continue
  source=(q/(n+'.lean')).read_text();upd='\n'.join('import '+ref.get(line[7:],line[7:]) if line.startswith('import ')else line for line in source.split('\n'));wr(q/(m+'.lean'),upd.encode())
 for it in items:
  if it['action']=='warm':it['name']=ref.get(it['name'],it['name']);it['requires']=[ref.get(x,x)for x in it['requires']]
  if it['name']==new:it['priority']=8.5
 expected=H(np.asarray(nval,dtype='<u2').tobytes())
 wr(d/'compact-owner-physical-source-replacement-map.json',(json.dumps({'cause':'original ordinary strict limit exhausted; no mathematical rejection or OOM recorded','wall':wall,'originalModule':old,'compactModule':new,'totalActualFieldEntries':len(nval),'originalAndRepackedLittleEndianAllFieldEntriesSHA256':expected,'trueInputSourceSHA256':H(src.encode()),'newSourceSHA256':H(t.encode()),'currentUnissuedVariants':ref},indent=2)+'\n').encode())
 wr(d/'immutable-queue-snapshots'/(H(previous)+'.json'),previous);tmp=cfg.with_suffix('.now-compact-'+str(os.getpid()));tmp.write_text(json.dumps(items,indent=2)+'\n');tmp.replace(cfg)
 print('identical field cells:',len(nval),'raw canonical array',expected,'old 2454 words vs new 78 owner/sender blocks; genuine free evaluations 518+12 (not 3662)',len(ref),'unissued variants changed, none accepted; compact source',H(t.encode()),'bytes',len(t))
