'''Aggregate sequential validation times only from accepted batch receipts.'''
import re,tarfile
from pathlib import Path
from collections import defaultdict
total=defaultdict(float); peak=defaultdict(int)
for a in sorted(Path('.').glob('D2-42772-0330-*.tar.gz')):
 if not a.is_file(): continue
 d=defaultdict(float); p=defaultdict(int)
 with tarfile.open(a) as f:
  for m in f:
   kind='strict' if m.name.endswith('.strict.log') else 'kernel' if m.name.endswith('.kernel.log') else None
   if kind is None: continue
   data=f.extractfile(m).read().decode('utf-8',errors='replace')
   for j,(w,pk,code) in enumerate(re.findall(r'wall=([0-9.]+) peakKiB=(\d+) exit=(\d+)',data)):
    k=kind if j==0 else 'audit'
    if int(code)==0:d[k]+=float(w);p[k]=max(p[k],int(pk))
 for k,v in d.items():total[k]+=v;peak[k]=max(peak[k],p[k])
 print(a.name,' '.join(f'{k}={v:.3f}s peak={p[k]}KiB' for k,v in sorted(d.items())))
print('Totals from available standardized wall records only:',' '.join(f'{k}={v:.3f}s peak={peak[k]}KiB' for k,v in sorted(total.items())))
