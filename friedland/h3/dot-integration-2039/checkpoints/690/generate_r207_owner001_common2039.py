from pathlib import Path
from hashlib import sha256
import json,re
D=Path('.'); P=D/'R5-r207-PackedDataSourceV7-2039'; Q=D/'R5-r207-Owner000PureSplitSource-2039'; A=D/'R5-r207-Owner000PhysicalGenericV4-2039'; W=D/'R5-r207-Owner001PhysicalPureSourceV1-2039'
def hash(p):return sha256(p.read_bytes()).hexdigest()
assert hash(P/'manifest.json')=='6b1c9d2e1717893ed25e90d7b4f2e5da016ca14314fa3d3f2a66d204fa32d026'
assert hash(A/'R5ActualR207Owner0002039.lean')=='3be832e33466fe497b93b68043e821817f9ed2ad739d9d8e05d01adf96b13769'
assert hash(Q/'R5ActualR207Owner000PureData2039.lean')=='a27bd8887bc303d208061ba61eaeb88188a3652396ddc61187f3fe56a70b4a24'
M=json.loads((P/'manifest.json').read_text());i=1;t=f'{i:03d}';assert M['ownerCharts'][i]['rows']==M['ownerCharts'][0]['rows'];W.mkdir(exist_ok=False)
NS='FACombo.R5.R5ActualR2072039';base=f'R5ActualR207Owner{t}'; outs={}; inputs={}
def read(p):inputs[str(p)]=hash(p);return p.read_text()
def emit(m,s):
 p=W/(m+'.lean');assert not p.exists();p.write_text(s);outs[p.name]=hash(p)
def raw(kind):
 z=next(z for z in M['products'] if z['name']==f'owner{t}'+kind);p=P/z['source'];assert hash(p)==z['sourceSHA'];return read(p)
pr=raw('Projected')
left=next(l.strip().split(':=',1)[1] for l in pr.splitlines() if l.strip().startswith('left:='))
emit(base+'PureData2039',f'''import R5ActualR207Owner000PureData2039
namespace {NS}
def Owner{t}LeftPack : Array Nat := {left}
def Owner{t}Nat (i:Fin 32) (j:Fin 132) : Nat :=
  let r:=Owner000SelForward[i.val]!
  let u:=cellForward[j.val]!%13
  let v:=cellForward[j.val]!/13
  (if r<13 then
      if u=r then (Yrows[{i}]!)[v]! else 0
   else
      if v=r-13 then (Xrows[{i}]!)[u]! else 0)%1000003
#print axioms Owner{t}Nat
#print axioms Owner{t}LeftPack
end {NS}
''')
emit('Check'+base+'PureData2039',f'import {base}PureData2039\n#check @{NS}.Owner{t}Nat\n#check @{NS}.Owner{t}LeftPack\n#print axioms {NS}.Owner{t}Nat\n#print axioms {NS}.Owner{t}LeftPack\n')
def subPure(s):
 s=s.replace('Owner000','Owner'+t)
 for k in ('Row','Width','Read'):s=s.replace('owner'+k,'owner'+t+k)
 return s
for tag in ['PureChunk00','PureChunk06','PureChunk12','PureChunk18','PureChunk24','PureChunk30','PureValid']:
 old=Q/('R5ActualR207Owner000'+tag+'2039.lean');emit(base+tag+'2039',subPure(read(old)))
 old=Q/('CheckR5ActualR207Owner000'+tag+'2039.lean');emit('Check'+base+tag+'2039',subPure(read(old)))
s=read(A/'R5ActualR207Owner0002039.lean').replace('Owner000','Owner'+t).replace('owner000','owner'+t)
lines=[]
for l in s.splitlines():
 if l.startswith(f'def Owner{t}Sel :') or l.startswith(f'theorem Owner{t}Sel_ok :'):continue
 if l.startswith(f'def Owner{t}Selection :'):l=f'def Owner{t}Selection : Fin 32↪Arm 13 21 := Owner000Selection'
 lines.append(l)
s='import R5ActualR207Owner0002039\n'+'\n'.join(lines)+'\n'
s=s.replace(f'Owner{t}SelForward','Owner000SelForward').replace(f'Owner{t}Sel.embedding','Owner000Sel.embedding').replace(f'Owner{t}Sel_ok','Owner000Sel_ok').replace(f'Owner{t}Sel ', 'Owner000Sel ')
s=s.replace('markData.active 0',f'markData.active {i}').replace('markData 0 X Y',f'markData {i} X Y').replace('Xrows[0]!',f'Xrows[{i}]!').replace('Yrows[0]!',f'Yrows[{i}]!')
assert 'Owner'+t+'Sel.' not in s and f'active_selected_armNat_read2039 (p:=1000003) markData {i} X Y' in s
emit(base+'2039',s);emit('Check'+base+'2039',read(A/'CheckR5ActualR207Owner0002039.lean').replace('Owner000','Owner'+t))
(W/'manifest.json').write_text(json.dumps(dict(status='SOURCE ONLY actual common-right/selection transport, pending new literal checks',inputs=inputs,outputs=outs),indent=2)+'\n')
print(len(outs))
