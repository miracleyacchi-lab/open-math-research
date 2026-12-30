from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent;C=W.parent/'h3-dot-fa-window';refs=[]
def load(n):
 p=C/n;raw=p.read_bytes();refs.append(dict(name=n,bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest()));return json.loads(raw)
R1=load('FA-Packet34-format-owners.json');D1=load('FA-Packet34-unique-plans.json');M1=load('FA-CompactReceiverMaxArm-1451.json');maxa={tuple(x[k] for k in ('a','b','c','r')):x['maxArm'] for x in M1}
R2=load('FA-OtherShift-compact-owners-869.json');D2=load('FA-OtherShift-unique-plans.json')
keys1={159,160,163,164};keys2={149,150,155,157};selected=[]
for family,rows,ds,keys in [('1451',R1,D1,keys1),('869',R2,D2,keys2)]:
 for row in rows:
  if row['a']==13 and row['b']==21 and row['r'] in keys:
   row=dict(row)
   if family=='1451':row['s']=2;row['maxArm']=maxa[tuple(row[k] for k in ('a','b','c','r'))]
   selected.append((family,row,ds))
 assert {r['r'] for fam,r,_ in selected if fam==family}==keys
assert len(selected)==8
selected.sort(key=lambda x:x[1]['r'])
unique=[];remap={};rr=[]
for fam,row,ds in selected:
 ids=[]
 for v in row['plans']:
  d=ds[v[0]];key=json.dumps(d,separators=(',',':'))
  if key not in remap:remap[key]=len(unique);unique.append(d)
  ids.append(remap[key])
 rr.append(([row[k] for k in ('a','b','c','r','s')],ids,row['maxArm']))
def arr(x):return '#['+','.join(map(str,x))+']'
def donor(z):
 d,M,ea,eb,y,A,B,p,q,mask=z
 return '⟨'+','.join([str(d),str(M),arr(A),arr(B),str(p),str(q),str(mask)])+'⟩'
mod='FAScalarBool1321EightV22039';ns='FAScalarBool1321Eight2039'
s='\n'.join(['import FAV24ScalarPacketTableV22039','open RectangularH3.FA2039S.ScalarPacketTable2039',f'namespace {ns}','set_option maxRecDepth 100000','set_option maxHeartbeats 15000000',f'def donors : Array Donor := {arr(map(donor,unique))}','def rows : Array Row := '+arr('⟨'+','.join([*map(str,k),arr(ids),arr(m)])+'⟩' for k,ids,m in rr),'theorem all_checked : ∀i:Fin 8, (rows[i.val]!).check donors=true := by decide +kernel','theorem all_valid : ∀i:Fin 8, (rows[i.val]!).valid donors := fun i=>Row.check_sound donors (rows[i.val]!) (all_checked i)','#print axioms all_checked','#print axioms all_valid',f'end {ns}',''])
p=W/(mod+'.lean');assert not p.exists();p.write_text(s)
q=W/('Check'+mod+'.lean');assert not q.exists();q.write_text(f'import {mod}\n#check @{ns}.all_checked\n#print axioms {ns}.all_checked\n#check @{ns}.all_valid\n#print axioms {ns}.all_valid\n')
z=W/(mod+'.manifest.json');assert not z.exists();z.write_text(json.dumps(dict(status='SOURCE ONLY literal eight known 13x21 frozen rows, no proof evaluation, no true FA membership/width closure',source=p.name,sourceSHA=hashlib.sha256(p.read_bytes()).hexdigest(),inputs=refs,keys=[{'family':fam,**{k:row[k] for k in ('a','b','c','r','s')}} for fam,row,_ in selected],donors=len(unique)),indent=2)+'\n')
print(p.name,len(unique),hashlib.sha256(p.read_bytes()).hexdigest(),[x[0] for x in rr]);print('manifest',hashlib.sha256(z.read_bytes()).hexdigest())
