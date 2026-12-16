"""Render one verified XOR bucket per reflected pair. No generated numerical
statement is trusted by Lean. Its output is intended for fresh scratch only.
Usage: python3 rev32.py DIR_OF_ORBIT_DATA28_AND_CHUNK28 PATH_TO_LOG 14-29-35
"""
from pathlib import Path as P
import sys,os,re,subprocess
tools,seedroot,tag = map(str,sys.argv[1:4])
a,b,c=map(int,tag.split('-')); ids=tag.replace('-','_')
inputs=P(seedroot,'binary-'+tag+'.log').read_text().splitlines()
n=int(inputs[-1].split('/')[1])
rank=(a*b*c+a+b+c-3)//(a+b+c-2)
s=rank//n;assert s*n==rank and n>1 and inputs[-1]==f'Full {n}/{n}'
p,q,r=(a-1)%n,(a*(b-1))%n,(a*b*(c-1))%n
def rev(h):return (p+q+r-h)%n
assert (p+q+r)%n==(a*b*c-1)%n
reps=[h for h in range(n) if h<=rev(h)]
assert all(rev(rev(h))==h for h in range(n))
print('rank',rank,'s',s,'n',n,'pqr',p,q,r,'reps',reps)
fn=f'EarlyRev{ids}W32'
path=P(fn+'Data')
assert not path.exists()
path.mkdir()
gen=P(tools,'orbit_data28.py').read_text().replace('        hid,card,seed,trials=line.split()', '        if h not in selected: continue\n        hid,card,seed,trials=line.split()')
env={'__name__':'local_orbit','selected':reps}
exec(compile(gen,'orbit_data28.py','exec'),env)
seedroot=str(P(seedroot).resolve());tools=str(P(tools).resolve())
os.chdir(path)
env['assemble'](a,b,c,seedroot)
subprocess.run([sys.executable,tools+'/chunk28.py',tag],check=True)
os.chdir('..')
mods=(path/('orbit-'+tag+'.order')).read_text().split()
assert len(mods)==len(reps)
new=[]
for g in range(0,len(mods),3):
 merged='import OrbitChunks28\nimport CompactHexTree\nimport KernelBool\nnamespace RectangularH3.OrbitFixed28\nset_option maxHeartbeats 96000000\nset_option maxRecDepth 32768\nset_option exponentiation.threshold 32768\n'
 for idx,m in enumerate(mods[g:g+3],g):
  src=(path/(m+'.lean')).read_text()
  start=src.index('private def '); end=src.index('end RectangularH3')
  merged+=re.sub(r'\b(row|step[0-9]+)\b',lambda t:'q'+str(idx)+'_'+t[1],src[start:end])+'\n'
 merged+='end RectangularH3.OrbitFixed28\n'
 name=fn+'Q'+str(g//3)
 P(name+'.lean').write_text(merged)
 new.append(name)
out=''.join('import '+name+'\n' for name in new)
out+='''import OrbitFreeRev32
import OrbitBinary28
import OrbitBucketGrid28
import Mathlib.Tactic.FinCases

namespace RectangularH3.OrbitFixed28
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
'''
A,B,C=f'weightA {a} {n}',f'weightB {a} {b} {n}',f'weightC {a} {b} {c} {n}'
out+=f'''theorem reflected_grid_{ids} : GridSpan {a} {b} {c} {rank} := by
  have hA : ∀ i : Fin {a}, {A} i.rev + {A} i = {p} := by decide +kernel
  have hB : ∀ j : Fin {b}, {B} j.rev + {B} j = {q} := by decide +kernel
  have hC : ∀ k : Fin {c}, {C} k.rev + {C} k = {r} := by decide +kernel
'''
for k in reps:
 out+=f'  have h{k} := hasBlock_of_binary (a:={a}) (b:={b}) (c:={c}) (s:={s}) (n:={n}) (h:={k}) D{ids}h{k}_ok\n'
out+=f'''  apply grid_of_independent_blocks (s:={s}) (p:=2) ({A}) ({B}) ({C})
  intro h
  fin_cases h
'''
for h in range(n):
 if h in reps:out+=f'  · exact h{h}\n'
 else:out+=f'  · exact Anchor.Rev32.reverseFree (k:={rev(h)}) (h:={h}) hA hB hC (by decide +kernel) h{rev(h)}\n'
out+=f'#print axioms reflected_grid_{ids}\nend RectangularH3.OrbitFixed28\n'
P(fn+'Grid.lean').write_text(out)
P(fn+'.order').write_text('\n'.join(new)+'\n'+fn+'Grid\n')
