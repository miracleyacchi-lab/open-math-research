"""Generate original-residual marked-arm certificates from the pinned 1353 chart, using accepted 1422 theorem templates."""
from pathlib import Path
import hashlib, subprocess, sys
import numpy as np
root=Path(__file__).resolve().parents[2]
droot=Path(__file__).resolve().parent
v=root/'h3-publish-1353/D8Gale'
old=root/'h3-publish-1422'
pins={
 'gale-actual-reuse-cert.npz':'094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a',
 'gale-nested-chart-cert.npz':'5542f4f47b73a1a3bf36081918cdc5c18ac40f15474c6cf514a5e0998cdd6402'}
for f,h in pins.items(): assert hashlib.sha256((v/f).read_bytes()).hexdigest()==h
d=np.load(v/'gale-nested-chart-cert.npz',allow_pickle=False)
a=np.load(v/'gale-actual-reuse-cert.npz',allow_pickle=False)
assert list(a['labels8'][:8])==list(range(375,383))
def pack(x,width):
    return hex(sum(int(q)<<(width*i) for i,q in enumerate(x)))
def arr(x):
    return '#['+','.join(x)+']'
mid=int(sys.argv[1]); mark=int(a['labels8'][mid]); assert 1<=mid<57
slot=f"(.inl {mid})" if mid<8 else f"(.inr {mid-8})"
cache="--cache" in sys.argv
p=droot/str(mark);p.mkdir(exist_ok=True);(p/'obj').mkdir(exist_ok=True);(p/'log').mkdir(exist_ok=True)
x,y=([0,4,8,12],[0,6,12,18,24,30,36,37]); arm_modules=[]
for tag,bs in [('X',x),('Y',y)]:
  for i,j in zip(bs,bs[1:]):
    subprocess.run([sys.executable,str(old/'D8Gale/gen_gale_arm1422.py'),str(v/'gale-actual-reuse-cert.npz'),
                    str(mark),str(p),tag,str(i),str(j-i)],check=True)
    nm=f'D8GaleArm{tag}{mark}{i}to{j}1422'
    arm_modules.append(nm)
    if cache:
        z=(p/(nm+'.lean')).read_text()
        z='import D8NWordRead1445\n'+z.replace('nWord1422','nWordCached1445').replace('(rowpack a)','(by simpa only [nWord_cached_read1445] using rowpack a)')
        (p/(nm+'.lean')).write_text(z)
tmp=p/'full.py'
tmp.write_text((old/'D8Gale/gen_gale_full_arm1422.py').read_text().replace('X=[0,2,6,10,12]',f'X={x}').replace('375',str(mark)))
subprocess.run([sys.executable,str(tmp),str(p/f'D8GaleArmFull{mark}1422.lean')],check=True)
tmp.unlink()
A=np.concatenate([d[f'c{mid}_pivot'],d[f'c{mid}_free_matrix']],axis=1).astype(np.int64)
U=d[f'c{mid}_left_inverse'].astype(np.int64); M=U@A
assert d[f'c{mid}_cols'].tolist()==list(range(49)) and d[f'c{mid}_free'].tolist()==list(range(49,57))
assert np.array_equal(M[:,:49]%1009,np.eye(49,dtype=np.int64))
assert np.array_equal(M[:,49:]%1009,(-a[f'local_basis8_{mid}'][:49].astype(np.int64))%1009)
N=a['pair_basis'].reshape(13,38,57).astype(np.int64)
X=a['raw_x'][mark].astype(np.int64);Y=a['raw_y'][mark].astype(np.int64)
assert np.array_equal(A,np.concatenate((np.einsum('ijk,j->ik',N,Y)[1:],np.einsum('ijk,i->jk',N,X)[1:]))%1009)
def source(n):
    return (old/'D8ArmNorm'/f'{n}1422.lean').read_text().replace('375',str(mark)).replace('(.inl 0)',slot)
def write(n,s): (p/f'{n}{mark}1445.lean').write_text(s)
names={f'D8MarkNorm{m}1422':f'D8MarkNorm{m}{mark}1445' for m in ['Words','Complete','Kernel']+[f'Tile{i}' for i in range(7)]}
def nameswap(s):
    for k,vv in names.items():s=s.replace(k,vv)
    return s
s=source('D8MarkNormWords')
ss=s.splitlines()
for i,line in enumerate(ss):
    if line.startswith('private def wds'): ss[i]='private def wds : Array Nat := '+arr(pack(t,26) for t in A)
    if line.startswith('private def lds'): ss[i]='private def lds : Array Nat := '+arr(pack(t,10) for t in U)
write('D8MarkNormWords',nameswap('\n'.join(ss)+'\n'))
for k in range(7):
    t=source(f'D8MarkNormTile{k}'); h=t.splitlines()
    for i,line in enumerate(h):
        if line.startswith('private def qds'): h[i]='private def qds : Array Nat := '+arr(pack(z//1009,16) for z in M[7*k:7*(k+1)])
    write(f'D8MarkNormTile{k}',nameswap('\n'.join(h)+'\n'))
for m in ['Complete','Kernel']:
    write(f'D8MarkNorm{m}',nameswap(source(f'D8MarkNorm{m}')))
t=nameswap((old/'D8ArmNorm/D8Mark375ActualKernel1422.lean').read_text().replace('375',str(mark)).replace('(.inl 0)',slot).replace('actual_first_mark_arm_containment1422',f'actual_mark{mark}_arm_containment1445'))
write('D8ActualKernel',t)
mods=arm_modules+[f'D8GaleArmFull{mark}1422',names['D8MarkNormWords1422']]+[names[f'D8MarkNormTile{i}1422'] for i in range(7)]+[names['D8MarkNormComplete1422'],names['D8MarkNormKernel1422'],f'D8ActualKernel{mark}1445']
(p/'MODULES.txt').write_text('\n'.join(mods)+'\n')
(p/'SOURCE-SHA256').write_text(''.join(f'{hashlib.sha256((p/(q+".lean")).read_bytes()).hexdigest()}  {q}.lean\n' for q in mods))
(p/'INPUT-PINS').write_text(''.join(f'{h}  {k}\n' for k,h in pins.items()))
src=(old/'D8ArmNorm/replay.sh').read_text()
if cache: src=src.replace('$S/obj:', '$S/obj:$B/h3-publish-1445/D8Cache/obj:')
(p/'replay.sh').write_text(src)
