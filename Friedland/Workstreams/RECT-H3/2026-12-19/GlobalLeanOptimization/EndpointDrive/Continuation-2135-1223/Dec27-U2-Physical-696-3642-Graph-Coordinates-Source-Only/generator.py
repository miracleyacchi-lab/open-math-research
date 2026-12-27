"""Source only, never changes the queue, parents or accepted Lean. No matrix elimination.
The representation is the graph of each original chart over its actual seven chosen coordinates.
The seven free rows and each sender chart's last three rows are literally identities.
Keep the same immutable words: exhaustively compare the graph representation's every entry
against the original 74 physical arrays + four original sender arrays before saving it.
"""
from pathlib import Path as P
import hashlib, json, numpy as np, re
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';o=d/'unissued-structural-free-coordinate-alternative'
o.mkdir(exist_ok=True)
n='U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27';t=(q/(n+'CompactRowWordsR2.lean')).read_text()
a=np.load(d/'candidate-202612270120/planes.npy',allow_pickle=False)
z=np.stack([np.load(d/f'candidate-202612270120/senderZ{i}.npy',allow_pickle=False)for i in (1,3,5,6)])
for x,y,h in ((a,'originalPhysical74OwnerWords696',7),(z,'originalPhysical4SenderWords696',3)):
 w=[int(b.strip(),0) for b in re.search(r'def '+y+r':Array Nat:=#\[(.*?)\]',t,re.S)[1].split(',')]; k=x.shape[1]
 assert len(w)==x.shape[0]
 for i in range(x.shape[0]):
  for j in range(k):
   for h0 in range(h):
    datum=(w[i]>>(10*(h*j+h0)))&1023
    if h==7 and j>=61 and j%2==1:rep=int((j-61)//2==h0)
    elif h==3 and j>=74:rep=int(j-74==h0)
    else:rep=datum
    assert datum==rep==x[i,j,h0],(i,j,h0)
t=re.sub(r'def ownerTruePlane696.*?\ndef sharedFreeSeven696', '''def ownerTruePlane696(o:Fin 74):Matrix (Fin 74) (Fin 7) K:=fun j h=>
 if 61≤j.val ∧ j.val%2=1 then (if (j.val-61)/2=h.val then 1 else 0)
 else (originalPhysicalCellOfWord696 (originalPhysicalOwnerRowWord696 o j) h.val:K)
def fullSenderKernelThree696(z:Fin 4):Matrix (Fin 77) (Fin 3) K:=fun j h=>
 if 74≤j.val then (if j.val-74=h.val then 1 else 0)
 else (originalPhysicalCellOfWord696 (originalPhysicalSenderRowWord696 z j) h.val:K)
def sharedFreeSeven696''',t,flags=re.S)
a0=t.index(' have whole:');a1=t.index('theorem each_of_the_four_native_senders_uses_',a0)
t=t[:a0]+''' intro o i k
 have r:61≤(sharedFreeSeven696 i).val ∧ (sharedFreeSeven696 i).val%2=1:=by
  change 61≤61+2*i.val ∧ (61+2*i.val)%2=1
  omega
 have coord:((sharedFreeSeven696 i).val-61)/2=i.val:=by
  change (61+2*i.val-61)/2=i.val
  omega
 rw [ownerTruePlane696,if_pos r,coord]
 by_cases e:i=k
 · subst k;rw [if_pos rfl,if_pos rfl];rfl
 · rw [if_neg (fun h=>e (Fin.ext h)),if_neg e];rfl

'''+t[a1:]
a0=t.index(' have whole:');a1=t.index('end RectangularH3.',a0)
t=t[:a0]+''' intro z i k
 change ZMod.val (if 74≤74+i.val then (if 74+i.val-74=k.val then (1:K) else 0) else _)=_
 have hi:74≤74+i.val:=by omega
 have hc:74+i.val-74=i.val:=by omega
 rw [if_pos hi,hc]
 by_cases e:i=k
 · subst k;rw [if_pos rfl,if_pos rfl];rfl
 · rw [if_neg (fun h=>e (Fin.ext h)),if_neg e];rfl
'''+t[a1:]
nn=n+'GenuineFreeGraphR3'
def put(f,b):
 if f.exists():assert f.read_bytes()==b,f
 else:f.write_bytes(b)
put(o/(nn+'.lean'),t.encode())
H=lambda b:hashlib.sha256(b).hexdigest()
js={'module':nn,'stage':'unissued source; no new strict/K/whole closure and no physical product recomputation','sameOriginalEntries':int(a.size+z.size),'sameOriginalPhysicalResiduesSHA256':H(a.astype('<u2').tobytes()+z.astype('<u2').tobytes()),'sourceSHA256':H(t.encode()),'structuredRowsPerOwner':[61+2*j for j in range(7)],'structuredRowsPerSender':[74,75,76],'physicallyCheckedStructuredEntries':74*7*7+4*3*3,'strictPolicy':'Use only against a concrete later diagnostic. The prior compact test and current FA priority are unchanged.'}
put(o/'source-only-physical-graph-equality-from-39256-original-entries.json',(json.dumps(js,indent=2)+'\n').encode());print(js)
