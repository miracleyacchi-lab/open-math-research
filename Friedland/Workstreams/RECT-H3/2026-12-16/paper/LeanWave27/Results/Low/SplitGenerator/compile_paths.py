from pathlib import Path
import subprocess as sp,ast,re,sys
from scope import roster
def basecall(args):
 return sp.run(args,check=True)
def generate(case):
 basecall(['./engine','11','0','300000','0',*case])
case=['11-80-82','11-114-118','11-137-139','11-240-246','11-351-355','11-418-420']
generate(case)
basecall([sys.executable,'routegen.py',*case])
Path('AopRoute11.lean').rename('AopRoute11D27.lean')
basecall([sys.executable,'gengrids11.py','D27'])
generate(['7-70-72','7-39-40'])
for a,skip in [(10,{(10,1),(10,3),(10,4),(11,6),(29,6)}),(12,{(12,3),(12,6)})]:
 L=ast.literal_eval(Path(f'roster{a}.txt').read_text())
 T=[f'{a}-{b}-{b+d}' for b,d in L if (b,d) not in skip]
 basecall(['./engine','11','0','85000','0',*T])
basecall([sys.executable,'genboth.py'])
