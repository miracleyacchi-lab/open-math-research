from pathlib import Path
import sys
exec(Path('../split35/inspect35.py').read_text().split('seen=set')[0])
i=int(sys.argv[1])
key,ps=list(json.load(open('left.json')).items())[i]
if i==12:ps=[ps[int(sys.argv[2])]]
pair=ps[0][1:-1].replace(',','_')
parent,n=key.rsplit('.',1)
stem,=Path('check/reductions').glob('*.R3.'+parent+'.lean')
mod='R_'+stem.stem.replace('.','_')
b=Path('Restore35.lean').read_text()
seen=set()
parts=[]
def tensor(k,t):
 if not (k.startswith('Unit'+pair+'_b') or k.startswith('Product'+pair+'_')):return t
 a=int(pair.split('_')[0])
 axis='a' if k.startswith('Unit') else 'x'
 m=re.search('(?s)def '+axis+r' : Array Nat := (.*?)(?=\n(?:def |theorem |set_option |#print|end ))',t)
 if not m:return t
 raw=m[1]
 vs=[int(n,16) for n in re.findall('0x[0-9a-f]+',raw)]
 if not vs:return t
 h=next((h for h in range(1,100) if (4*h+4)*a==len(vs)),None)
 if not h:return t
 center=k.endswith('center')
 w=h*h if center else 4*h+4
 def factor(row,r,c):
  mat=[(row>>(10*c*i))% (1<<(10*c)) for i in range(r)]
  assert row>>(10*c*r)==0
  yy=next((x for x in mat if x),0)
  if not yy:return 0,0
  j=next(j for j in range(c) if (yy>>(10*j))&1023)
  inv=pow((yy>>(10*j))&1023,-1,1009)
  xx=[((v>>(10*j))&1023)*inv%1009 for v in mat]
  for i,v in enumerate(mat):
   if v==0 and xx[i]==0:continue
   for l in range(c):assert ((v>>(10*l))&1023)==xx[i]*((yy>>(10*l))&1023)%1009
  return sum(v<<(10*i) for i,v in enumerate(xx)),yy
 vals=[]
 for v in vs:
  x,y=factor(v,a,w)
  if center:
   b,c=factor(y,h,h)
   y=b+(c<<(10*h))
  vals.append(hex(x+(y<<(10*a))))
 code='(eval% ((#['+','.join(vals)+'] : Array Nat).map (H2Numbers.rebuild '+str(a)+' '+str(w)+' '+str(h if center else 0)+')) : Array Nat)'
 if axis=='x':code+='.map expand'
 return t[:m.start(1)]+code+'\n'+t[m.end(1):]
def rec(k):
 if k in seen:return
 seen.add(k)
 t=src(k)
 t=tensor(k,t)
 if k.startswith(('Product'+pair+'_','Restrict_'+pair+'_')):
  def regen(m):
   w=re.search(r'productCheck \d+ \d+ (\d+) a x y',m[2])
   if not w:return m[0]
   return 'def y : Array Nat := eval% (H2Numbers.negProduct '+w[1]+' a x)\n'+m[2]
  t=re.sub(r'(?ms)^def y : Array Nat := (.*?)(^theorem [^\n]*.*?^end Friedland.Word.Numeric[^\n]*)',regen,t)
 if k=='Binary':t='\n'.join(t.splitlines()[:104])
 if k.startswith('Unit'+pair+'_') and 'def expand ' in t:
  m=re.search(r'check (\d+) a x',t)
  if m:
   t,cnt=re.subn(r'(?s)def x : Array Nat := \(#\[.*?\] : Array Nat\).map expand',f'def x : Array Nat := eval% (H2Numbers.inverseRows {m[1]} a expand)',t)
   if not cnt:t,cnt=re.subn(r"(?s)def x : Array Nat := Array.mk \[.*?\]",f"def x : Array Nat := eval% (H2Numbers.inverseRows {m[1]} a expand)",t)
   assert cnt==1,k
 if k=='SquareNew':
  t=t.split('-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionProjectedHead')[0]
 if k=='SquarePivot':
  t=re.sub(r'\bF\b','(ZMod 1009)',t.replace('local notation "F" => ZMod 1009',''))
 deps=D[k]['dependencies']
 if k=='Square61':
  deps=['SeedFamily']
  t='namespace ResearchVerification.Friedland.SquareH2.Square61\nopen SquareWidthAnchors PivotWitness\nset_option maxRecDepth 50000\nset_option maxHeartbeats 6500000\nstructure Format'+t.split('structure Format')[1].split('def smallMap')[0]+'\nend ResearchVerification.Friedland.SquareH2.Square61\n'
 if k=='Bundle8_33':return rec('PanelSound')
 for d in deps:rec(d)
 t=re.sub(r'(?ms)^theorem square_from_(?:blocks|compact|packed) .*?(?=^#print)', '',t)
 if 'OtherBlocks' in k:
  t=re.sub(r'(?ms)^(?:def|theorem) c(?!'+pair+r'_)[0-9].*?(?=^(?:def |theorem |end |#print)|\Z)','',t)
 t='\n'.join(l for l in t.splitlines() if not l.startswith(('import ','#print','#oma_guard')))
 parts.append('section\n'+t+'\nend\n')
rec(C[pair]['root'])
body=b.split(f'theorem checked{i} : goal{i} := by')[1].split('#print')[0]
if i==12:
 j=int(sys.argv[2])
 g=(j+1)//4
 n='H'+str((j if g==0 else (j+1)%4)+1)
 stem=Path('check')/Path('../split35/files').read_text().splitlines()[g+1]
 assert ps[0] in stem.read_text().split('def '+n+' : Prop :=')[1].split('def H')[0].split('theorem main')[0]
 mod='R_'+stem.stem.replace('.','_')
 body=body.split('  rcases')[0]+'  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h\n'+next(l for l in body.splitlines() if l.endswith('verified_'+pair))+'\n'
s=f'import OMAReductions.{mod}\nimport Mathlib\n'+''.join(parts)+b.split('\n',1)[1].split('-- R3')[0]+'end RestoredH2\nopen RestoredH2\n'+f'theorem OMA.solution : OMA.{mod}.{n} := by'+body
s=s.replace('import Mathlib\n','import Mathlib\n'+Path('../split35/Invert.lean').read_text().split('\n',1)[1],1)
s=s.replace("Array.mk [\n0x","#[\n0x")
s=s.replace('import Mathlib\n','import Mathlib\n'+Path('../split35/rebuild').read_text(),1)
pool={}
# Use original Schur data as sparse XOR updates of the recomputed product.
rawy=src('Product'+pair+'_0_center').split('def y :')[1].split(']')[0]
origY=[int(x,16) for x in re.findall('0x[0-9a-f]+',rawy)]
def deltaS(m):
 vs=[int(x,16) for x in re.findall('0x[0-9a-f]+',m[1])]
 if len(vs)!=len(origY):return m[0]
 diff=','.join(hex(a^b) for a,b in zip(origY,vs))
 return 'def S : Array ℕ := eval% (Array.zipWith (fun a b : Nat => a ^^^ b) _root_.Friedland.Word.Numeric.Product'+pair+'_0_center.y (#['+diff+'] : Array Nat))'
s=re.sub(r'def S : Array ℕ := (#\[[^\]]+\])',deltaS,s)
s=s.replace('import Mathlib\n','import Mathlib\n'+Path('../split35/multiply').read_text(),1)
expdefs={}
def intern(m):
 code=m[0].rstrip()
 name='H2Numbers.spread'+str(len(expdefs))
 if code not in expdefs:expdefs[code]=name
 return 'def expand := '+expdefs[code]+'\n'
s=re.sub(r'(?ms)^def expand \(y:Nat\) : Nat :=\n.*?(?=^def a )',intern,s)
s=s.replace('import Mathlib\n','import Mathlib\n'+''.join(t.replace('def expand ', 'def '+n+' ',1)+'\n' for t,n in expdefs.items()),1)
def convert(m):
 return '(#['+m[1].replace('expand ','')+'] : Array Nat).map expand'
s=re.sub(r'Array.mk \[(\s*expand 0x[a-f0-9]+(?:,\s*expand 0x[a-f0-9]+)*\s*)\]',convert,s)
s=s.replace('import Mathlib\n','import Mathlib\n'+Path('../split35/unpack').read_text(),1)
def packed(h):
 a=h[2:]; nums=[];pos=0;r=0
 for m in re.finditer('0{8,}|$',a):
  b=a[pos:m.start()]
  for i in range(0,len(b),1000):
   chunk=b[i:i+1000];n=len(chunk)*4;z=skip if i==0 and pos else 0
   while z>4095:nums.append((0,4095,0));z-=4095
   nums.append((n,z,int(chunk,16)))
  skip=4*len(m[0]);pos=m.end()
 if skip:raise ValueError()
 if pos and a.endswith('0'*8):
  z=4*(len(a)-len(a.rstrip('0')))
  while z>4095:nums.append((0,4095,0));z-=4095
  nums.append((0,z,0))
 for n,z,x in nums:r=(r<<(n+z))+x
 assert r==int(h,16)
 out=0
 for n,z,x in reversed(nums):out=(((out<<n)+x)<<24)+(z<<12)+n
 return hex(out)
def pooldef(raw,name):
 vs=re.findall('0x[0-9a-f]+',raw)
 alt='eval% ((#['+','.join(map(packed,vs))+'] : Array Nat).map H2Numbers.unpack)'
 return 'def '+name+' : Array Nat := '+min([raw,alt],key=len)+'\n'
def poolarr(m):
 raw=m.group()
 if len(raw)<1000:return raw
 if raw not in pool:pool[raw]='H2Numbers.rows'+str(len(pool))
 return pool[raw]
s=re.sub(r'#\[\s*0x[\da-f]+(?:,\s*0x[\da-f]+)*\s*\]',poolarr,s)
s=re.sub(r"(?m)^--[^\n]*\n","",s)
idx=s.index('section')
def weighted():
 import ast
 def values(p):return ast.literal_eval(re.search('def '+p+r': [^\n]*? := #(\[.*?\])',s)[1])
 labels=values('labels')
 idxs=values('indices')
 N=len(labels)
 t=int(re.search(r'def template \(t:Fin \d+\) : Fin (\d+)',s)[1])
 step=max(y for x,y in idxs)+1
 groups=re.findall(r'H2Numbers.rows\d+',s.split('def blocks: Array (Array ℕ) := ')[1].split(']')[0])
 assert len(groups)==t
 last=s.split('namespace Friedland.Word.Numeric.Unit'+pair+'_last\n')[1].split('end Friedland.Word.Numeric.Unit')[0]
 name=re.search('def a : Array Nat := (H2Numbers.rows[0-9]+)',last)[1]
 def nums(q):
  a=next(x for x,y in pool.items() if y==q)
  return [int(x,16) for x in re.findall('0x[0-9a-f]+',a)]
 blocks=[nums(q) for q in groups]
 out=nums(name)
 assert len(idxs)==N==len(out)
 coeff={}
 for (x,y),v in zip(idxs,out):
  u=blocks[x%t][y]
  for l in labels:
   a,b=u&1023,v&1023
   if a and (x,l) not in coeff:coeff[x,l]=(b*pow(a,-1,1009))%1009
   assert a*coeff.get((x,l),0)%1009==b
   u>>=10;v>>=10
  assert not (u or v)
 def arr(xs):return '#['+','.join(map(str,xs))+']'
 width=max(labels)+1
 c=arr([coeff.get((i,l),0) for i in range(max(x for x,y in idxs)+1) for l in range(width)])
 code=f"""def {name} : Array Nat := eval% (Id.run do
  let blocks : Array (Array Nat) := {arr(groups)}
  let labels : Array Nat := {arr(labels)}
  let ix : Array (Nat × Nat) := {arr(idxs)}
  let cs : Array Nat := {c}
  let mut rows : Array Nat := #[]
  for (x,y) in ix do
    let mut u := ((blocks[x%{t}]?).getD #[])[y]?.getD 0
    let mut v := 0
    let mut shift := 0
    for l in labels do
      let a := ((u%1024)*(cs[x*{width}+l]?.getD 0))%1009
      v := v + (a <<< shift)
      shift := shift + 10
      u := u >>> 10
    rows := rows.push v
  return rows)
"""
 return name,code
lastName,lastCode=weighted()
s=s[:idx]+''.join(pooldef(a,name) for a,name in pool.items() if name!=lastName)+lastCode+s[idx:]
s=re.sub(r'(?m)^set_option (maxHeartbeats|maxRecDepth) [0-9]+ *$','',s).replace('/--','/-')
s=re.sub(r'(?m)^(?=(?:(?:noncomputable|private|protected) )*(?:theorem|lemma|def|instance|abbrev) )','set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n',s)
s=s.replace("set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef H2Numbers.", "def H2Numbers.").replace("set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef expand ", "def expand ")
s=re.sub(r"\n{3,}","\n\n",s)
s=re.sub(r'(?m)^end (ResearchVerification\.Friedland\.SquareH2\.PivotWitness\.Mark\.\w+)\nend\n+end\n+section\n+section\nnamespace \1\nopen _root_.Friedland.Word.Numeric HeadCoreFiniteKernel\n','',s)
s=re.sub(r'(?ms)^theorem residualCellV\w+RangeFrom\d+Len\d+ .*?(?=^(?:theorem |def |end |section|namespace |open )|\Z)','',s)
s=re.sub(r'(?m)^    exact \(_root_.Friedland.FinIntervals.close (residualCellV\w+?) \(by decide\) .*? z\) t$',r'    have hz : ∀ z, \1 z := by unfold \1; decide +kernel\n    exact hz z t',s)
s=re.sub(r'(?m)^set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n(?=theorem \w+ : [^\n]*? := _root_.Friedland.FinIntervals.join)','',s)
#write
def patchblocks(s):
 a=int(pair.split('_')[0])
 bname=re.search(r'^def blocks: Array .*? := #\[(H2Numbers.rows\d+)\]$',s,re.M)[1]
 coords=[(int(i),int(j)) for i,j in re.findall(r'⟨(\d+),⟨(\d+),by decide',re.search('def coords : .*',s)[0])]
 locs=[]
 for i in range(a):
  g=re.search(r'def c'+pair+'_d'+str(i)+r'U .*?: Fin (\d+) × Fin \d+ := \(#\[(.*?)\]',s)
  h=int(g[1])
  locs.append([i*h*h+int(p)*h+int(q) for p,q in re.findall(r'\((\d+),(\d+)\)',g[2])])
 assert len(coords)==sum(map(len,locs))
 ys=','.join('Friedland.Word.Numeric.Restrict'+pair+'t0g'+str(i)+'.y' for i in range(a))
 code=f"""def {bname} : Array Nat := eval% (Id.run do
  let loc : Array (Nat × Nat × Nat) := #[{','.join(f'({i},{j},{locs[i][j]})' for i,j in coords)}]
  let ys : Array (Array Nat) := #[{ys}]
  let ss := ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel{pair}_0.S
  let mut out := #[]
  for r in [:ss.size] do
    let mut v := 0
    let mut z := 0
    for (i,j,l) in loc do
      let y := (ys[i]?.getD #[])[r]?.getD 0
      let x := (ss[r]?.getD 0 >>> (10*l))%1024
      let u := (y >>> (10*j))%1024
      v := v + (((x+1009-u)%1009) <<< (10*z))
      z := z+1
    out := out.push v
  return out)
"""
 s=s.replace(pooldef(next(x for x,y in pool.items() if y==bname),bname).strip(), '')
 assert 'def '+bname+' :' not in s
 s=s.replace(lastCode.strip(),'')
 assert 'def '+lastName+' :' not in s
 ns='Friedland.Word.Numeric.Unit'+pair+'_last'
 unit=s[s.index('namespace '+ns):s.index('end '+ns)+len('end '+ns)]
 s=s.replace(unit,'')
 dest=s.index('namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W'+pair+'\n')
 assert s.index('def S : Array ℕ')<dest
 return s[:dest]+code+'\n'+lastCode+'\n'+unit+'\n'+s[dest:]
s=patchblocks(s)
s=re.sub(r'(?m)(?:^set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n)+(?=end |set_option maxRecDepth 50000 in)','',s)
s=re.sub(r'(?m)^end (ResearchVerification\.Friedland\.SquareH2\.PivotWitness\.Mark\.(?:Close|W)\w+)\nend\nend\nsection\n+section\nnamespace \1\nopen (?:LiteralParameterGlue _root_.Friedland.Word.Numeric|_root_.Friedland.Word.Numeric HeadCoreFiniteKernel)\n','',s)
s=re.sub(r'(?ms)^def H2Numbers.spread\d+ \(y:Nat\) : Nat :=.*?^  y\s*','',s)
s=s.replace('import Mathlib\n','''import Mathlib
def H2Numbers.widen (x : Nat) : Nat := Id.run do
  let mut y := 0
  for j in [:x.log2/10+1] do
    y := y + (((x >>> (10*j))%1024) <<< (39*j))
  return y
''',1)
s=re.sub(r'def expand := H2Numbers.spread\d+','def expand := H2Numbers.widen',s)
s=re.sub(r'(?m)^def x : Array Nat := (.*\.map expand)$',r'def x : Array Nat := eval% (\1)',s)
s=re.sub(r'\n{3,}','\n\n',s)
s=s.replace('import Mathlib\n','''import Mathlib
def H2Numbers.narrow (v : Nat) : Nat := Id.run do
  let mut y := 0
  for j in [:v.log2/39+1] do
    y := y + (((v >>> (39*j))%1024) <<< (10*j))
  return y
''',1)
drop=set()
for a,b,k in re.findall(r'productCheck (\d+) \d+ (\d+) (c'+pair+r'_d\d+)A ',s):
 def row(letter):return re.search('def '+k+letter+r' : Array Nat := (H2Numbers.rows\d+)',s)[1]
 x,y,z=map(row,'XYZ')
 drop.update([x,z])
 s=s.replace('def '+k+'X : Array Nat := '+x+'\n',f'def {k}X : Array Nat := eval% (H2Numbers.inverseRows {a} {k}A H2Numbers.widen)\n')
 s=s.replace('def '+k+'Z : Array Nat := '+z+'\n',f'def {k}Z : Array Nat := eval% ((H2Numbers.negProduct {b} ({k}X.map H2Numbers.narrow) ({y}.map H2Numbers.widen)).map H2Numbers.widen)\n')
saved_target=n
for n in drop:
 if len(re.findall(n+r'\b',s))==1:
  s=s.replace(pooldef(next(x for x,y in pool.items() if y==n),n).strip(),'')
n=saved_target
p=Path('check/proofs')/(stem.stem+'.'+n+'.lean')
if len(s.encode()) <= 1894400:p.write_text(s)
print(i,pair,len(seen),len(s.encode()),p)
