from pathlib import Path
import re
from functools import reduce
a,b,c,r=9,25,27,103
e,W=a*b-r,(a*b-r)*c
stem='ShortSeed9_25_27';tag='Q9_25_27'
s=Path(stem+'Base.lean').read_text()
src=s[s.index('def '+tag+'_'):s.index('set_option exponentiation.threshold')]
red=next(ln for ln in s.splitlines() if ln.startswith('def '+tag+'_red'))
xy=[x for x in Path(stem+'Transpose.lean').read_text().splitlines() if x.startswith('def '+tag+'_')]
ns='namespace RectangularH3.QuotientBinary.Thin19\n'
end='end RectangularH3.QuotientBinary.Thin19\n'
setopts='set_option exponentiation.threshold 8192\nset_option maxRecDepth 16384\nset_option maxHeartbeats 96000000\n'
Path('SeedThin9_25_27Data.lean').write_text('import PackedReduced\nimport CompactHexTree\n'+ns+setopts+src+red+'\n'+'\n'.join(xy)+'\n'+end)
z=int(re.findall('0x([0-9a-f]+)',src.split(f'def {tag} : Data := ')[1])[:3][-1],16)
def words(name,n):
 blocks=[list(map(lambda v:int(v,16),w.split(':'))) for w in re.findall(r'^def '+tag+'_'+name+r'[0-9]+ : FastBinary.Tree := hex_tree% "([0-9a-f:]+)"',src,re.M)]
 d=(len(blocks)-1).bit_length()
 assert len(blocks)==2**d,(name,len(blocks))
 def get(i):
  u=int(format(i%(1<<d),'0%db'%d)[::-1],2)
  return blocks[u][i>>d]
 return [get(i) for i in range(n)]
u=words('u',r*a);v=words('v',r*b);uc=words('uc',e*a);vc=words('vc',e*b)
def prod(q,s,end):
 out=0
 for t in range(s,end):
  x=0
  for i in range(a):
   if (uc[q*a+i]>>t)&1:x^=u[t*a+i]
  for j in range(b):
   if (vc[q*b+j]>>t)&1:x^=v[t*b+j]
  zt=(z>>(t*c))&((1<<c)-1)
  for k in range(c):
   if (zt>>k)&1:out^=x<<(W*k)
 return out
mods=[]
for n in range(0,e,4):
 m=f'SeedThin9_25_27Slice{n}';mods.append(m)
 out='import Thin8Halves\nimport SeedThin9_25_27Data\nimport KernelBool\n'+ns+setopts
 for q in range(n,min(n+4,e)):
  P=prod(q,0,51);S=prod(q,51,r)
  assert P^S==sum(1<<(q*c+k*(W+1)) for k in range(c)),q
  out+=f'''theorem thin9_25_27_row_{q} : labelsRow {tag}_red {tag}_xt1 {tag}_yt1 {a} {b} {q}=true := by kernel_bool_refl
private def split_{q} : Nat := 0x{P:x}
private theorem lo_{q} : (Binary.accum (summand {tag}_red {W} {a} {b} {c} {q}) 51 == split_{q}) = true := by kernel_bool_refl
private theorem hi_{q} : suffixCheck {tag}_red {W} {a} {b} {c} {q} 51 52 split_{q} = true := by kernel_bool_refl
theorem thin9_25_27_prod_{q} : labelsProductCheck {tag}_red {W} {a} {b} {c} {r} {q} = true :=
  from_halves {tag}_red {W} {a} {b} {c} {q} 51 52 split_{q} lo_{q} hi_{q}
'''
 Path(m+'.lean').write_text(out+end)
Path('thin.order').write_text('\n'.join(['SeedThin9_25_27Data']+mods)+'\n')
old=Path('/workspace/scratch/2ad3bf610b58/w20-eight/Thin8Link.lean').read_text()
old=old.replace('8_33_34','9_25_27').replace('thin8Row','thin9x25Row').replace('thin8Product','thin9x25Product').replace(' 8 33 ',' 9 25 ').replace('4794','3294').replace(' 34 123 ',' 27 103 ')
Path('Thin9x25Link.lean').write_text(old)
t='import Thin9x25Link\n'+ ''.join(f'import {m}\n' for m in mods)+'\nnamespace RectangularH3.QuotientBinary\n'+setopts
for kind,pred,trans in [('row',f'labelsRow {tag}_red {tag}_xt1 {tag}_yt1 {a} {b}','thin9x25Row'),('prod',f'labelsProductCheck {tag}_red {W} {a} {b} {c} {r}','thin9x25Product')]:
 t+=f'theorem thin9_25_27_{kind}s : ∀ q < {e}, {pred} q = true := by\n  let p : Nat → Bool := {pred}\n  have h0 := check_zero p\n'
 for q in range(e):
  t+=f'  have h{q+1} := check_step (p := p) (n := {q}) h{q} ({trans} {q} Thin19.thin9_25_27_{kind}_{q})\n'
 t+=f'  exact h{e}\n'
t+=f'''theorem seed_9_25_27 : GridSpan 9 25 27 103 :=
  labels_grid (D:={tag}_red) (X:={tag}_xt1) (Y:={tag}_yt1) (a:=9) (b:=25) (c:=27) (e:=122) (r:=103)
    (by decide) {tag}_old {tag}_xlab {tag}_ylab thin9_25_27_rows {tag}_ub thin9_25_27_prods

#print axioms seed_9_25_27
end RectangularH3.QuotientBinary
'''
Path('SeedThin9_25_27Final.lean').write_text(t)
print(len(mods), 'shards')
