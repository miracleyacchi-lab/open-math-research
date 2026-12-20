from pathlib import Path
import re,sys
bank,a,m=map(int,sys.argv[1:])
p=Path('/tmp/h3-conn')
def good(x):
 return all((f:=p/'logs'/(x+t)).exists() and 'exit=0' in f.read_text() for t in ('.strict','.kernel'))
pool={}
for f in (p/'src').glob(f'G29DirectTile{bank}A{a}B*M{m}N*Canonical.lean'):
 if not good(f.stem):continue
 b,n=map(int,re.fullmatch(rf'G29DirectTile{bank}A{a}B(\d+)M{m}N(\d+)Canonical',f.stem).groups())
 if b not in pool or n>pool[b][0]:pool[b]=(n,f.stem)
b=0; out=[]
while b in pool:
 n,f=pool[b];out.append((b,n,f));b+=n
print(b)
if not out:exit()
name=f'G29DirectBand{bank}A{a}M{m}W{b}'
if (p/'src'/f'{name}.lean').exists():exit()
before='import G29TileCoverageGrid\n'+'\n'.join(f'import {f}' for r,n,f in out)
defs='\n'.join(f'''
private theorem certifiedAt{r} :
    LeadingRectangle {bank} (canonicalLeadingFactors {bank}) {a} {r} {m} {n} :=
  LeadingRectangle.ofFin (by decide) (by decide) Direct{bank}A{a}B{r}M{m}N{n}.covered
''' for r,n,f in out)
def tree(xs):
 if len(xs)==1:return f'certifiedAt{xs[0][0]}'
 k=len(xs)//2
 return f'(LeadingRectangle.joinCols {tree(xs[:k])} {tree(xs[k:])})'
(p/'src'/f'{name}.lean').write_text(before+'\nnamespace RectangularH3.External.G29\n'+defs+f'''
theorem directBand{bank}A{a}M{m}W{b} :
    LeadingRectangle {bank} (canonicalLeadingFactors {bank}) {a} 0 {m} {b} :=
  {tree(out)}

#print axioms directBand{bank}A{a}M{m}W{b}
end RectangularH3.External.G29
''')
