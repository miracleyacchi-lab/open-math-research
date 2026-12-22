from pathlib import Path
from collections import Counter
import subprocess,sys,csv
d=Path(__file__).resolve().parent
goals=['EarlyThirdGridFromQuotas100','EarlyThirdGroupBalance100','ThirdGridReceiptBridgeNext','ThirdOfficialAfterRestored387Ends']
ns=[]
for g in goals:
 rows=[s.split('\t') for s in subprocess.check_output([sys.executable,str(d/'early_dag.py'),g],text=True).splitlines()]
 ns.append([r[1] for r in rows if r[0]=='ORDERED'])
benefit=Counter(v for row in ns for v in row)
first={row[0] for row in ns if row}
order=dict.fromkeys(v for r in [ns[2],ns[3],ns[0],ns[1]] for v in r)
w=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
w.writerow(['priority_order','module','roots_blocked','first_needed_in_current_orders','goals'])
for i,m in enumerate(order,1):w.writerow([i,m,benefit[m],m in first,','.join(g for g,rr in zip(goals,ns) if m in rr)])
