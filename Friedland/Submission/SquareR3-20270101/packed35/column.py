import re,json,sys,hashlib
from pathlib import Path
p=Path(__file__).resolve().parent
for k in sys.argv[1:]:
 f=Path(json.loads((p/'files.json').read_text())[k]['path'])
 s=f.read_text()
 i=s.index('def matchResidualRow ')
 m=re.match(r'def matchResidualRow \(i:Fin (\d+)\) : Prop :=\n  ∀ \(t:Fin 1\) \(z:Fin (\d+)\), (let l:=.*\n.*\n.*\n.*)\n',s[i:])
 r,n,body=m.groups()
 j=s.index('\n',s.index('theorem matchResidual :',i))
 t=s[i:i+m.end()]+f'''
def oneColumn (z:Fin {n}) (t:Fin 1) (i:Nat) : Bool :=
  {body.replace('(idx z).1','(idx z).1;').replace('i.val','i').replace('%1009 =','%1009 ==')}

def columnOK (z:Fin {n}) : Prop := ∀ t:Fin 1, scan (oneColumn z t) {r} = true
'''
 ns='_root_.Friedland.FinIntervals.'
 def build(a,b):
  global t
  name=f'col{a}x{b}'
  sig=f'theorem {name} : {ns}holds columnOK {a} {b} (by decide) := '
  if b<=max(16,2800//int(r)):
   t+=f'set_option maxRecDepth 50000 in\nset_option maxHeartbeats 5000000 in\n{sig}by\n  unfold {ns}holds columnOK\n  decide +kernel\n'
  else:
   c=b//2
   u,v=build(a,c),build(a+c,b-c)
   t+=sig+f'{ns}join columnOK {a} {c} {b-c} (by decide) {u} {v}\n'
  return name
 root=build(0,int(n))
 t+=f'''
theorem matchResidual : ∀ i,matchResidualRow i := by
  intro i t z
  have h : ∀ z,columnOK z := {ns}close columnOK (by decide) {root}
  have e := _root_.Friedland.Word.Numeric.at_index (oneColumn z t) {r} (h z t) i.val i.isLt
  unfold oneColumn at e
  exact eq_of_beq e
'''
 s=s[:i]+t+s[j:]
 if len(s.encode())>1894400:
  s=re.sub(r'(?m)^set_option maxRecDepth 50000 in\n(?=set_option maxHeartbeats 4000000 in\n(?:def|theorem) )','',s,count=900)
 f.write_text(s)
 print(k,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
