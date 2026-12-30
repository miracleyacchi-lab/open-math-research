#!/usr/bin/env python3
"""Fixed QR medium/large packed product and inverse proof SOURCE generator.
Only consumes original selected raw certificates, not rank searches. Reuses
exact accepted Gen packing methods from the pinned V4 generator as source.
No Lean or data pivot discovery here.
"""
import json,hashlib,sys,numpy as np
from pathlib import Path
ROOT=Path(__file__).resolve().parent;FB=ROOT.parent/'h3-dot-fb-lead'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=FB/'gen_fb_all_pairs_v2.py';assert sha(src)=='a2856a4549cdbc994863b99b6ab87e17707b08b3aa216bac6f6364b8b0497072'
s=src.read_text();a=s.index('def pack(');b=s.index('def i_tag(',a)
# Only pure packing/class methods, never original top-level loads or generator invocation.
P=1009;B=1<<40;BM=1<<30;ABASE=1<<10
def i_tag(x):return str(x)
exec(s[a:b],globals())
pins={14:('271701604b835b9780726771493e1c1bb4f4da7140a4c6183a65d433b39c30b9','a42c9fd5c9da71dd8f4f27bf14c4e2bb9ed60cbbc0bf6ad238ef33799600cbcd'),15:('a25d06f82736081e8881d7f469f46790d977e3abcbfa68986a5d10c3b13adb18','67b788495db145666d7f45fbe0b7242623ae88ff60519a4c13e6a6768e62afca')}
def run(idx):
 f=ROOT/f'qr-fixed-minimal-v3/key{idx:02d}.npz';m=ROOT/f'qr-fixed-minimal-v3/key{idx:02d}.json';assert (sha(f),sha(m))==pins[idx]
 z=np.load(f);meta=json.loads(m.read_text());assert meta['npz_sha256']==sha(f)
 for key in z.files:assert hashlib.sha256(z[key].astype('<i8').tobytes()).hexdigest()==meta['array_sha256'][key]
 ns=f'RectangularH3.FAOriginalQR2039.FixedKey{idx:02d}Packed';mods=[]
 def save(g,name,aud):
  g.add('\n'.join('#print axioms '+x for x in aud));g.add(f'end {ns}');p=FB/f'{name}.lean';assert not p.exists();p.write_text(''.join(g.s));(FB/f'{name}Type.lean').write_text(f'import {name}\nopen {ns}\n'+'\n'.join('#check @'+x+'\n#print axioms '+x for x in aud)+'\n');mods.append((name,sha(p)))
 def header(g,imports):
  g.add('\n'.join('import '+x for x in imports));g.add(f'''open Matrix
open scoped BigOperators
namespace {ns}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
abbrev K := ZMod 1009
open RectangularH3.FBOriginalV24''')
 N,U=z['A'].shape;P0,D=z['B'].shape;W=z['J'].shape[0];G=z['F'].shape[0];H=z['M'].shape[0];assert (N,U,P0,D,W,G,H)==(24,16,25,39,8,14,112)
 name0=f'QRFixedKey{idx:02d}PackedRawV1_2039';g=Gen(idx);header(g,['FBPackedPhysicalProduct','FBRadixProduct']);
 for key,w in [('J',10),('F',10),('V',20),('W',10),('M',10)]:g.mat(key+'nat',z[key],w)
 save(g,name0,['Jnat','Fnat','Vnat','Wnat','Mnat'])
 name1=f'QRFixedKey{idx:02d}PackedJVV1_2039';g=Gen(idx);header(g,[name0]);g.product('JVPack',z['J'],z['V'],'Jnat','Vnat','JVnat',1023,1046529);save(g,name1,['JVPackprod'])
 name2=f'QRFixedKey{idx:02d}PackedFWV1_2039';g=Gen(idx);header(g,[name0]);g.product('FWPack',z['F'],z['W'],'Fnat','Wnat','FWnat',1023,1023);save(g,name2,['FWPackprod'])
 name3=f'QRFixedKey{idx:02d}PackedInverseV1_2039';g=Gen(idx);header(g,[name0]);g.inv_full('IM',z['M'],z['Minv']);
 # Prove the raw inverse input is exactly the raw M supplied to the other stages.
 g.forall('sameM',H,H,lambda i,j:f'IMA {i} {j}=Mnat {i} {j}',8)
 g.add('''theorem inverseOriginal : natZMatrix 1009 Mnat * IMInv = 1 := by
  have e:IMA=Mnat:=funext (fun i=>funext (sameM i))
  rw [←e]
  exact IMinverse''');save(g,name3,['IMinverse','inverseOriginal'])
 print(idx,mods)
for i in map(int,sys.argv[1:]):run(i)
