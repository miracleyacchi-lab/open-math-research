#!/usr/bin/env python3
"""Generate literal small key00 certificate Lean source from fixed raw data only."""
from pathlib import Path
import numpy as np,hashlib,json
p=Path(__file__).resolve().parent;f=p/'qr-fixed-minimal-v3/key00.npz';m=p/'qr-fixed-minimal-v3/key00.json'
assert hashlib.sha256(f.read_bytes()).hexdigest()=='373d4558bac676ecfff24752e69f2aedb866bf4d2cc0d649527cb3a8d7f764d8'
assert hashlib.sha256(m.read_bytes()).hexdigest()=='2c916653baea9d2405148a015901d93e726610ced5a4263c6c83919a9b2c20d7'
z=np.load(f);meta=json.loads(m.read_text())
for n in z.files:assert hashlib.sha256(z[n].astype('<i8').tobytes()).hexdigest()==meta['array_sha256'][n]
assert meta['selected_labels']==[[0,l,0,0,0,0,0] for l in range(6)]
assert list(z['pA'])==list(range(8)) and list(z['pB'])==list(range(11)) and list(z['fA'])==[8,9,10] and list(z['fB'])==[11,12]
def mat(name,typ):
 a=z[name];u,v=a.shape;arr='!['+','.join('!['+','.join(map(str,row))+']' for row in a.tolist())+']';return f'def {name} : Matrix (Fin {u}) (Fin {v}) {typ} := Matrix.of {arr}\n'
s='''import QRLocalWitnessFromProjectedV3_2039
import Mathlib.Data.Matrix.Notation
namespace RectangularH3.FAOriginalQR2039.FixedKey00
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
abbrev K := ZMod 1009
abbrev p : QRPairSpec2039 := ⟨13,5,⟨1,2,0⟩,⟨1,2,0⟩,false,by decide +kernel,by decide +kernel⟩
'''
for n in ['X','Y','RX','RY']:s+=mat(n,'ℤ')
for n in ['J','F','invA','invB','M','Minv']:s+=mat(n,'K')
s+='''
def factors : QRLocalFactors2039 p where
  X := fun i j => (X i j:ℂ)
  Y := fun i j => (Y i j:ℂ)
  RX := fun i j => (RX i j:ℂ)
  RY := fun i j => (RY i j:ℂ)
  sameX := by intro l l' h hs; cases hs
  sameY := by intro l l' j j' h h' hs; cases hs

def A : Matrix (QRLOsrc2039 p) (QRLU2039 p) ℤ := fun i j => X i (qrlocalFreeA p j)*Y i (qrlocalFreeB p j)
def B : Matrix (QRLP2039 p) (QRLD2039 p) ℤ := fun i j =>
  if h:i.val<qrlNr p then RX ⟨i.val,h⟩ (qrlocalRecvA p j)*RY ⟨i.val,h⟩ (qrlocalRecvB p j)
  else if j.val=qrlCp p*(qrlt p).width then 1 else 0

def row (h:Fin 6) : QRLOsrc2039 p := ⟨h.val,by have hh:=h.isLt;omega⟩
def pick (h:Fin 6) : QRLCorr2039 p := .inl (row h,⟨0,by decide +kernel⟩)
def v (h:Fin 6) (i:QRLOsrc2039 p) : ℤ := if i=row h then 1 else 0
def w (h:Fin 6) (j:QRLD2039 p) : ℤ := X (row h) (qrlocalRecvA p j)

def pa : QRLU2039 p ↪ QRLOsrc2039 p := ⟨fun i=>⟨i.val,by have h:=i.isLt;change i.val<8 at h;omega⟩,by intro i j e;exact Fin.ext (congrArg Fin.val e)⟩
def fa : Fin 3 ↪ QRLOsrc2039 p := ⟨fun i=>⟨8+i.val,by have h:=i.isLt;omega⟩,by intro i j e;apply Fin.ext;have h:=congrArg Fin.val e;omega⟩
def pb : QRLP2039 p ↪ QRLD2039 p := ⟨fun i=>⟨i.val,by have h:=i.isLt;change i.val<11 at h;omega⟩,by intro i j e;exact Fin.ext (congrArg Fin.val e)⟩
def fb : Fin 2 ↪ QRLD2039 p := ⟨fun i=>⟨11+i.val,by have h:=i.isLt;omega⟩,by intro i j e;apply Fin.ext;have h:=congrArg Fin.val e;omega⟩

-- Each obligation is the exact fixed finite algebra, not a numeric rank assertion.
def cert : QRProjectedCertificate2039 (W:=Fin 3) (G:=Fin 2) A B v w where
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
  entries := by decide +kernel
  cinv := by decide +kernel
#print axioms cert
end
end RectangularH3.FAOriginalQR2039.FixedKey00
'''
out=p.parent/'h3-dot-fb-lead/QRFixedKey00CertificateV1_2039.lean';assert not out.exists();out.write_text(s)
(out.parent/'QRFixedKey00CertificateV1_2039Type.lean').write_text('import QRFixedKey00CertificateV1_2039\n#check @RectangularH3.FAOriginalQR2039.FixedKey00.cert\n#print axioms RectangularH3.FAOriginalQR2039.FixedKey00.cert\n')
print(hashlib.sha256(out.read_bytes()).hexdigest())
