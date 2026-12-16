from pathlib import Path
def plain(n):
 return {tuple(map(int,z.split())) for z in open(n)}
def active(n):
 return [tuple(map(int,z.split()[:3])) for z in open(n) if z.split()[3]!='-1']
S=plain('unresolved17C')
A=active('split2'); B=sum((active('split'+str(i)) for i in [3,4,5]),[])
U=set(A+B)
assert len(U)==len(A)+len(B) and U<=S
miss=S-U
print('Split2',len(A),'Split3-5',len(B),'distinct',len(U))
print('Lower direct total:',26430-len(miss),'Outside:',len(miss))
print('PACKETS31 outside:',sorted(plain('pack31.in')&miss))
Path('unresolved17D').write_text(''.join(' '.join(map(str,v))+'\n' for v in sorted(miss)))
