#!/usr/bin/env python3
"""Exact literal small certificate generator; uses already accepted generic integer factor read.
Not a rank computation. Only known original key IDs with frozen exact raw data.
"""
from pathlib import Path
import hashlib,json,sys,numpy as np
p=Path(__file__).resolve().parent
pins={2:('6eb9c8e40edcb3f3eaef136cdd3bd965223b3c523b9265606745ed47cd9c155b','b41674e152cb6f9c79b497077aef99551532cbc515c8b3d4787660de65f97653'),6:('a8d87509baf3b9dc461c02bd137bae92bdcf3120bf477566f92d860fc65d5677','2ce10d6bb96cb20fbc0f2848ac2bebdccf09cee330e9b736248763d8adae1a90'),7:('8e71e5880e8ed253ff485cdd586c06e1deb33a3f1e16bcb5d5a52ab8297f4cc1','d54e4aaafc6de74a6b83d58956b7e95af812f943af76fdbce641a9d2921c87e1')}
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def run(idx):
 f=p/f'qr-fixed-minimal-v3/key{idx:02d}.npz';meta=p/f'qr-fixed-minimal-v3/key{idx:02d}.json'; assert (sha(f),sha(meta))==pins[idx]
 z=np.load(f);q=json.loads(meta.read_text());a,k,n,h,s,m,g,t,same=q['shape'];N,U=z['A'].shape;P,D=z['B'].shape;W=z['J'].shape[0];G=z['F'].shape[0];H=z['M'].shape[0]
 for key in z.files:assert hashlib.sha256(z[key].astype('<i8').tobytes()).hexdigest()==q['array_sha256'][key]
 def mat(name,typ):
  aa=z[name];u,v=aa.shape;arr='!['+','.join('!['+','.join(map(str,row))+']' for row in aa.tolist())+']';return f'def {name} : Matrix (Fin {u}) (Fin {v}) {typ} := Matrix.of {arr}\n'
 fr='true' if same else 'false';ns=f'RectangularH3.FAOriginalQR2039.FixedKey{idx:02d}'
 txt=f'''import QRLocalIntegerFactorsV2_2039
import Mathlib.LinearAlgebra.Matrix.Notation
namespace {ns}
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
abbrev K := ZMod 1009
abbrev p : QRPairSpec2039 := ⟨{a},{k},⟨{n},{h},{s}⟩,⟨{m},{g},{t}⟩,{fr},by decide +kernel,by decide +kernel⟩
'''
 for key in ['X','Y','RX','RY']:txt+=mat(key,'ℤ')
 for key in ['J','F','invA','invB','M','Minv']:txt+=mat(key,'K')
 assert not same # current small batch distinct, no same-factor proof assumptions
 txt+='''
def factors : QRLocalIntegerFactors2039 p where
  X := X
  Y := Y
  RX := RX
  RY := RY
  sameX := by intro l l' h hs; cases hs
  sameY := by intro l l' j j' h h' hs; cases hs
'''
 # literal selected label, exactly the original descriptor. Current small batch all ordinary B.
 labels=[]
 for kind,l,i,j,v,ra,rb in q['selected_labels']:
  assert kind==0
  labels.append(f'.inl (⟨{l},by decide +kernel⟩,⟨{rb},by decide +kernel⟩)')
 txt+=f'def pick : Fin {H}→QRLCorr2039 p := !['+','.join(labels)+']\n'
 # Exact old pivot lists, direct contiguous embedding when possible; arbitrary row choice not introduced.
 for name,arr,na,nb,src,dst in [('pa','pA',U,N,'QRLU2039 p','QRLOsrc2039 p'),('fa','fA',W,N,f'Fin {W}','QRLOsrc2039 p'),('pb','pB',P,D,'QRLP2039 p','QRLD2039 p'),('fb','fB',G,D,f'Fin {G}','QRLD2039 p')]:
  vals=list(map(int,z[arr]));assert len(vals)==na and len(set(vals))==na and max(vals)<nb
  if vals==list(range(vals[0],vals[0]+na)):
   off=vals[0];ex='i.val' if off==0 else f'{off}+i.val';
   txt+=f'def {name} : {src} ↪ {dst} := ⟨fun i=>⟨{ex},by change {ex}<{nb};have h:=i.isLt;change i.val<{na} at h;omega⟩,by intro i j e;apply Fin.ext;have hh:=congrArg (fun z:{dst}=>z.val) e;change {off}+i.val={off}+j.val at hh;omega⟩\n'
  else:
   txt+=f'def {name}Map : {src}→{dst} := !['+','.join(f'⟨{v},by decide +kernel⟩' for v in vals)+']\n'
   txt+=f'def {name} : {src} ↪ {dst} := ⟨{name}Map,by intro i j e;exact (show ∀ i j:{src}, {name}Map i={name}Map j→i=j from by decide +kernel) i j e⟩\n'
 txt+=f'''
def cert : QRProjectedCertificate2039 (W:=Fin {W}) (G:=Fin {G}) (qrIntegerA factors) (qrIntegerB factors)
    (fun h=>qrIntegerV factors (pick h)) (fun h=>qrIntegerW factors (pick h)) where
  J := J
  F := F
  pA := pa
  fA := fa
  pB := pb
  fB := fb
  coverA := by decide +kernel
  coverB := by decide +kernel
  annA := by decide +kernel
  annB := by decide +kernel
  idA := by decide +kernel
  idB := by decide +kernel
  invA := invA
  invB := invB
  pivA := by decide +kernel
  pivB := by decide +kernel
  flatten := finProdFinEquiv
  Cproj := M
  Cinv := Minv
  entries := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  cinv := by decide +kernel

theorem localWitness : QRLocalWitness2039 p := qr_integer_localWitness2039 factors pick cert
#print axioms cert
#print axioms localWitness
end
end {ns}
'''
 # explicit parenthesized codomain and proof of i.val<... for each bound.
 out=p.parent/f'h3-dot-fb-lead/QRFixedKey{idx:02d}GenericV1_2039.lean';assert not out.exists();out.write_text(txt)
 (out.parent/(out.stem+'Type.lean')).write_text(f'import {out.stem}\n#check @{ns}.localWitness\n#print axioms {ns}.cert\n#print axioms {ns}.localWitness\n');print(idx,sha(out))
for i in map(int,sys.argv[1:]):run(i)
