import re, sys
from pathlib import Path
root,out=map(Path,sys.argv[1:3]); data=root/'h3-band-window0/src/BandWindow0PhysicalData.lean'; A=root/'h3-band-window0/src/BandWindow0ExactData.lean'
def vals(p,k): return list(map(int,re.search(r'def '+k+r'\s*:[^\n]*?#\[([0-9,\s]+)\]',p.read_text())[1].split(',')))
C=vals(data,'win0Cwords')[12*34:13*34]
K=vals(data,'win0Kwords0')
for offset,w,name in [(0,2,'BandCWActual0W21312.lean'),(2,4,'BandCWActualSplit2W41312.lean')]:
 s=(root/'h3-band-1312'/name).read_text(); s=s.replace('namespace RectangularH3.LowDeficit.BAND','import BandC12Join1331\nnamespace RectangularH3.LowDeficit.BAND',1)
 for nm,nums in [('c',C),('r',vals(A,'win0AWords')[360+offset:360+offset+w]),('q',[sum(C[i]*(673*K[10*i+j]%1009) for i in range(34))//1009 for j in range(offset,offset+w)])]:
  if nm=='r': assert nums==[sum(C[i]*(673*K[10*i+j]%1009) for i in range(34))%1009 for j in range(offset,offset+w)]
  s=re.sub(r'(private def '+nm+r'\s*[^\n]+?#\[)[^]]+', lambda m:m[1]+','.join(map(str,nums)), s)
 s=s.replace('win0CRead 9 i','win0CRead 12 i').replace('win0_C9_actual_tape1248 i','c12_actual_words1331 i').replace('win0Physical win0K 9','win0Physical win0K 12').replace('win0A 9','win0A 12')
 s=s.replace(f'cw_physical_9_{offset}W{w}1312',f'cw_physical_12_{offset}W{w}1331')
 (out/f'BandCWRow12_{offset}W{w}1331.lean').write_text(s)
