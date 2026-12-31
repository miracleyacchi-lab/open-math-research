from pathlib import Path
from hashlib import sha256
import json,re,argparse
D=Path(__file__).resolve().parent
P=D/'R5-r207-PackedDataSourceV7-2039'
Q=D/'R5-r207-Owner000PureSplitSource-2039'
A=D/'R5-r207-Owner000PhysicalGenericV4-2039'
B0=D/'R5-r207-Owner000ProductBundleActual-2039'
B1=D/'R5-r207-Owner001CommonRightV2Source-2039'
CR=D/'R5-r207-Owner001CommonRightSource-2039'
T1=D/'R5-r207-Owner001PhysicalPureSourceV1-2039'
parser=argparse.ArgumentParser(description='Dedicated-only physical owner source, no proof or rank execution')
parser.add_argument('--owner',type=int,required=True,choices=[2,3,4,9,10,11,12,13,14,15,16])
parser.add_argument('--source-only',required=True,action='store_true')
opt=parser.parse_args();i=opt.owner;t=f'{i:03d}'
W=D/f'R5-r207-Owner{t}PhysicalPureSourceV1-2039'
B=D/f'R5-r207-Owner{t}CommonRightV2Source-2039'
assert not W.exists() and not B.exists()
def hash(p):return sha256(p.read_bytes()).hexdigest()
assert hash(P/'manifest.json')=='6b1c9d2e1717893ed25e90d7b4f2e5da016ca14314fa3d3f2a66d204fa32d026'
assert hash(A/'R5ActualR207Owner0002039.lean')=='3be832e33466fe497b93b68043e821817f9ed2ad739d9d8e05d01adf96b13769'
assert hash(Q/'R5ActualR207Owner000PureData2039.lean')=='a27bd8887bc303d208061ba61eaeb88188a3652396ddc61187f3fe56a70b4a24'
# Fail closed on every prior source/manifest and accepted proof seal before creating output directories.
assert hash(D/'generate_r207_owner001_common2039.py')=='de8b6042fcea79eb8b3977a6db00bf0a5b5a1ece0b72a50529ad60166ba31b20'
assert hash(T1/'manifest.json')=='ed981580e7fe4508a628bf9dc4becb7c865b16413fae1f2df7b3d994521d420b'
assert hash(B1/'manifest.json')=='b62aa1ccd1fd4fb803e8be8f4f4b7da384512d6cc61ea221a47f77e4fe39b73c'
oldPure=json.loads((T1/'manifest.json').read_text())
for k,v in oldPure['inputs'].items():
    assert hash(D/k)==v,(k,v)
oldBundle=json.loads((B1/'manifest.json').read_text())['R5R207Owner001Bundle2039']
assert hash(B1/'R5R207Owner001Bundle2039.lean')==oldBundle['sourceSHA']
assert hash(B1/'CheckR5R207Owner001Bundle2039.lean')==oldBundle['typeSHA']
seals={}
def verify_seal(folder,module,digest):
    q=folder/(module+'.PASS')
    assert hash(q)==digest,(q,digest)
    seals[str(q.relative_to(D))]=digest
    for line in q.read_text().splitlines():
        hh,leaf=line.split(None,1);leaf=leaf.strip()
        assert Path(leaf).name==leaf and hash(folder/leaf)==hh,(q,leaf)
verify_seal(B0,'R5R207Owner000Bundle2039','e110e2d59834abefab22aba9a1cce2596269703bfb6d7d2c0c2100d91efd744c')
verify_seal(B0,'CheckR5R207Owner000Bundle2039','18d8d80b1a52e19821d6add8952d899c5a6cc64bbb75690f5c24ef6e48b7700e')
verify_seal(Q,'R5ActualR207Owner000PureData2039','4e2bdec647bbf82f19535bc5e3be25c991e158b1c87a7bbc2dc1dca745bcb8f3')
verify_seal(Q,'CheckR5ActualR207Owner000PureData2039','756316453d648541ee1c81ab92da5e12d4e71ab842ec5b28f5d02b8f2991f1a3')
verify_seal(A,'R5ActualR207Owner0002039','e91cedf570a8f52bb652965ad6b1f5e75602f806b359ffc90d1f383a94e7d3f4')
verify_seal(A,'CheckR5ActualR207Owner0002039','21c892c43adcc4a900796fc1e48b8352d3343187644f128f5e998c24230f78e9')
verify_seal(CR,'FAR5PackedRectCommonRight2039','65c6d27e12a3c3a76532b23cfc0ec0bdae68797323813621e8c786401e38e486')
verify_seal(CR,'CheckFAR5PackedRectCommonRight2039','513074331a5412504ee89c7016eb053b580f3fc5afc1d2c653fbaad9e4e0e1d6')
verify_seal(B1,'R5R207Owner001Bundle2039','848fabb145876278d0d588746efbbe5168e92be3a9b996a51f546b5d665cecad')
verify_seal(B1,'CheckR5R207Owner001Bundle2039','8a6f7e9a085d5450cc490f953d52186c5ea8668ae52b3699b533c4852bd89657')
M=json.loads((P/'manifest.json').read_text())
assert M['key']==[13,21,100,207,66] and M['prime']==1000003
assert M['ownerCharts'][i]['owner']==i
assert M['ownerCharts'][i]['rows']==M['ownerCharts'][0]['rows']
assert M['ownerCharts'][i]['rows']==list(range(12))+list(range(13,33))
records={}
for tag,shape in ((f'owner{t}Projected',[32,132,66]),
                  (f'owner{t}DedicatedPaperA',[32,32,66]),
                  ('owner000Projected',[32,132,66])):
    hits=[z for z in M['products'] if z['name']==tag]
    assert len(hits)==1
    z=hits[0]
    assert z['shape']==shape
    assert hash(P/z['source'])==z['sourceSHA'] and hash(P/z['json'])==z['jsonSHA']
    j=json.loads((P/z['json']).read_text())
    assert [j['m'],j['k'],j['n']]==shape and j['p']==1000003
    records[tag]=(z,j)
prj=records[f'owner{t}Projected'][1]
pa=records[f'owner{t}DedicatedPaperA'][1]
common=records['owner000Projected'][1]
assert all(prj[f]==common[f] for f in ('right','wideRight','base','quotientBase'))
assert pa['right']==prj['rem']
NS='FACombo.R5.R5ActualR2072039';base=f'R5ActualR207Owner{t}'; outs={}; inputs={}
def read(p):
 inputs[str(p.relative_to(D))]=hash(p)
 return p.read_text()
def emit(m,s):
 p=W/(m+'.lean');assert not p.exists();p.write_text(s);outs[p.name]=hash(p)
def raw(kind):
 z=next(z for z in M['products'] if z['name']==f'owner{t}'+kind);p=P/z['source'];assert hash(p)==z['sourceSHA'];return read(p)
pr=raw('Projected')
pap=raw('DedicatedPaperA')
for z,j in records.values():
 inputs[str((P/z['source']).relative_to(D))]=z['sourceSHA']
 inputs[str((P/z['json']).relative_to(D))]=z['jsonSHA']
template=read(B1/'R5R207Owner001Bundle2039.lean')
checkTemplate=read(B1/'CheckR5R207Owner001Bundle2039.lean')
pattern=r'(?ms)^def data : PackedRectLiteral2039 where\n.*?(?=^theorem data_valid)'
def one_data(s):
 hits=re.findall(pattern,s);assert len(hits)==1
 return hits[0]
bodies=iter([one_data(pr),one_data(pap)])
assert len(re.findall(pattern,template))==2
bundle=re.sub(pattern,lambda m:next(bodies),template).replace('owner001','owner'+t)
check=checkTemplate.replace('Owner001','Owner'+t).replace('owner001','owner'+t)
assert f'namespace R5Packedr207_owner{t}Projected2039' in bundle
assert f'namespace R5Packedr207_owner{t}DedicatedPaperA2039' in bundle
assert bundle.count('PackedRectLiteral2039.valid_of_common_right2039')==1
assert 'R5Packedr207_owner000Projected2039.data_valid rfl rfl rfl rfl' in bundle
assert bundle.count('theorem data_valid')==2 and bundle.count('theorem data_sound')==2
assert one_data(pr) in bundle and one_data(pap) in bundle
# All original hashes and common equalities have now been checked.
W.mkdir(exist_ok=False);B.mkdir(exist_ok=False)
bm=f'R5R207Owner{t}Bundle2039'
(B/(bm+'.lean')).write_text(bundle)
(B/('Check'+bm+'.lean')).write_text(check)
bundleMeta={
 bm:{'sourceSHA':hash(B/(bm+'.lean')),'typeSHA':hash(B/('Check'+bm+'.lean'))},
 'owner':i,'status':'SOURCE ONLY; no new Lean or rank execution',
 'originalManifestSHA':hash(P/'manifest.json'),
 'generatorSHA':hash(Path(__file__).resolve()),
 'parents':seals,
 'inputs':dict(inputs)}
(B/'manifest.json').write_text(json.dumps(bundleMeta,indent=2)+'\n')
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
(W/'manifest.json').write_text(json.dumps(dict(
 owner=i,status='SOURCE ONLY actual common-right/selection transport, pending new literal checks',
 generatorSHA=hash(Path(__file__).resolve()),
 originalManifestSHA=hash(P/'manifest.json'),
 bundleManifestSHA=hash(B/'manifest.json'),
 parents=seals,inputs=inputs,outputs=outs),indent=2)+'\n')
print('OWNER',t,'BUNDLE_MANIFEST',hash(B/'manifest.json'),'PURE_MANIFEST',hash(W/'manifest.json'),'PURE_OUTPUTS',len(outs))
