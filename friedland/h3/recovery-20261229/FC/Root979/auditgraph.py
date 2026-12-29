from pathlib import Path as P
import sys
w=P(sys.argv[1]) if len(sys.argv)>1 else P('/workspace/scratch/c823fa9179f0/recovery950')
new= (P(__file__).resolve().parent/'modules.txt').read_text().split()
old=(w/'all-modules.txt').read_text().split()
lines=P('graph979.raw').read_text().splitlines()
assert lines[-1].startswith('OK')
got={s.split('\t')[1] for s in lines if s.startswith('M\t')}
for x in ['Root951','Remainder269']:
 assert x in got
assert len(got)==len(lines)-1
assert set(new)<=got
a=set(old)|{'Root951','Remainder269'}|set(new)
assert a==got,(len(got),a-got,got-a)
print('Dependency comparison against H3_U4_Recovery951.zip')
print('Root950 inherited modules',len(old))
print('Original residual recovery modules',2)
print('Added modules',len(new))
print('Unexpected or missing modules',len(got^a))
print('Total modules',len(got))
print(lines[-1])
