from pathlib import Path
import json,random,sys,itertools
from replay_ternary import chunks

# Distinct normalized first factors. Remaining factors are not constrained.
def points(a,b,c,r,rng):
 x = [v for v in itertools.product(range(3),repeat=a) if next((k for k in v if k),0)==1]
 return [[list(v),[rng.randrange(3) for _ in range(b)],[rng.randrange(3) for _ in range(c)]] for v in rng.sample(x,r)]

def run(a,b,c):
 n=a*b*c;r=(n+a+b+c-3)//(a+b+c-2)
 rng=random.Random(int(f'{a}{b}{c}01838'))
 for s in range(60):
  P=points(a,b,c,r,rng)
  try:
   d=chunks(a,b,c,P)
  except AssertionError:
   print(a,b,c,r,'failed attempt',s,flush=True);continue
  Path(f'tern-{a}-{b}-{c}.json').write_text(json.dumps(P,separators=(',',':'))+'\n')
  k=f'T{a}_{b}_{c}'
  typ=f'{k} {a} {b} {c} {r}'
  src='import FourthGapTernaryRows\nimport KernelBool\nnamespace RectangularH3.Ternary\n'
  src+=f'def {k} : Data :=\n  ⟨'+',\n   '.join(f'(0x{d[j]:x},0x{d[j+1]:x})' for j in range(0,12,2))+'⟩\n'
  src+='set_option maxRecDepth 16384\nset_option exponentiation.threshold 8192\nset_option maxHeartbeats 64000000\n'
  root='third_slice_zero'
  for i in range(a):
   name=f'{k}_slice{i}'
   src+=f'private theorem {name} : thirdSlice {typ} {i} = true := by kernel_bool_refl\n'
   root=f'(third_slice_step {root} {name})'
  src+=f'theorem {k}_verified : check {typ} = true := third_of_slices {root}\n'
  src+=f'#print axioms {k}_verified\nend RectangularH3.Ternary\n'
  Path(f'GF3Data{a}_{b}_{c}.lean').write_text(src)
  print(a,b,c,r,'FULL',s,flush=True)
  return
 raise ValueError((a,b,c))
for key in sys.argv[1:]:
 run(*map(int,key.split('-')))
