from pathlib import Path
from search import make,pivots

Q={
 (4,4,6): [(6, 2, 57), (13, 4, 56), (10, 13, 9), (15, 5, 54), (2, 9, 23), (1, 10, 26), (3, 1, 62), (9, 11, 60)],
 (4,4,7): [(6, 6, 6), (10, 2, 18), (12, 9, 83), (3, 10, 12), (9, 4, 119), (1, 13, 92), (15, 1, 17), (11, 5, 28), (8, 11, 47)],
 (4,4,8): [(13, 2, 134), (1, 11, 30), (9, 13, 1), (14, 15, 136), (2, 12, 210), (12, 14, 92), (15, 1, 248), (11, 9, 189), (8, 4, 245), (10, 10, 5)]
}

def data(a,b,c,pts):
 n=a*b*c
 r=(n+a+b+c-3)//(a+b+c-2)
 assert len(pts)==r
 m=a+b+c
 words=[bytearray((r*s*n+7)//8) for s in (a,b,c)]
 cols=make(r,a,b,c,pts)
 basis=pivots(cols)
 assert len(basis)==n
 for j in range(n):
  q=0;d=1<<j
  while d:
   x,s=basis[d.bit_length()-1]
   d^=x;q^=s
  while q:
   lo=q&-q; idx=lo.bit_length()-1; q^=lo
   t,i=divmod(idx,m)
   if i<a: block=0; width=a
   elif i<a+b: block=1; width=b; i-=a
   else: block=2; width=c; i-=a+b
   bit=(t*width+i)*n+j
   words[block][bit>>3]|=1<<(bit&7)
 u,v,w=(int.from_bytes(w,'little') for w in words)
 x,y,z=(sum(p[h]<<(t*s) for t,p in enumerate(pts)) for h,s in enumerate((a,b,c)))
 return x,y,z,u,v,w

def write_one(a,b,c,pts):
 r=len(pts)
 name=f'F{a}_{b}_{c}'
 fields=data(a,b,c,pts)
 result='''import PackedGF2

/-! The six integers encode first the point coordinates, then simultaneous
velocity words for every basis tensor. All bit identities reduce in the kernel. -/

namespace RectangularH3.Binary

'''
 result+=f'def {name} : Data :=\n'
 result+='  ⟨'+',\n   '.join(hex(v) for v in fields)+'⟩\n\n'
 import json
 settings=Path('binary_options.json')
 t=json.loads(settings.read_text()).get(f'{a}_{b}_{c}',{}) if settings.exists() else {}
 result+=f'''set_option exponentiation.threshold {t.get('exponentiation.threshold',4096)} in
set_option maxHeartbeats {t.get('maxHeartbeats',64000000)} in
theorem {name}_verified : check {name} {a} {b} {c} {r} = true := by rfl

#print axioms {name}_verified

end RectangularH3.Binary
'''
 Path(f'GF2Data{a}_{b}_{c}.lean').write_text(result)
if __name__=='__main__':
 for (a,b,c),pts in Q.items():
  write_one(a,b,c,pts)

