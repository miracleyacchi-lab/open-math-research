from pathlib import Path
import re,collections,csv,hashlib,datetime
P=Path('h3-publish-1716-1223'); rows=[]; sums=collections.defaultdict(lambda:[0,0.,0.,0.,0.,0.,0,0,0]); accept=[]
for line in (P/'Operations/SEALED-INDEX.tsv').read_text().splitlines():
 f,lane,m,b,src,obj=line.split('\t');f=Path(f);d=f.parent
 a=(d/(m+'.strict.log')).read_text();k=(d/(m+'.kernel.log')).read_text();g=(d/(m+'.guard.tsv')).read_text()
 logs=re.findall(r'wall=([\d.]+) peakKiB=(\d+) exit=(\d+)',a);ks=re.findall(r'wall=([\d.]+) peakKiB=(\d+) exit=(\d+)',k); assert len(logs)>=2 and len(ks)>=1 and all(z[2]=='0' for z in logs+ks),(m,logs,ks)
 s,sp=float(logs[0][0]),int(logs[0][1]);au,ap=float(logs[1][0]),int(logs[1][1]);kk,kp=float(ks[-1][0]),int(ks[-1][1]);gd={x.split('\t')[0]:float(x.split('\t')[1]) for x in g.splitlines() if '\t' in x};wait=gd['entered']-gd['queued'];hold=gd['left']-gd['entered'];
 rows.append([lane,m,s,au,kk,sp,ap,kp,round(wait,3),round(hold,3),str(f)])
 u=sums[lane];u[0]+=1;u[1]+=s;u[2]+=au;u[3]+=kk;u[4]+=wait;u[5]+=hold;u[6]=max(u[6],sp);u[7]=max(u[7],ap);u[8]=max(u[8],kp)
 accept.append([lane,m,src,obj,hashlib.sha256((d/(m+'.strict.log')).read_bytes()).hexdigest(),hashlib.sha256((d/(m+'.kernel.log')).read_bytes()).hexdigest(),hashlib.sha256(f.read_bytes()).hexdigest(),'accepted','accepted','accepted','propext/Classical.choice/Quot.sound',b,str(f)])
for n,rs,h in [('METRICS.tsv',rows,['lane','module','strict_s','audit_s','K_s','strict_peakKiB','audit_peakKiB','K_peakKiB','guard_wait_s','guard_hold_s','receipt']),('ACCEPTANCE.tsv',accept,['lane','module','source_sha256','object_sha256','strict_sha256','kernel_sha256','receipt_sha256','strict','audit','K','allowed_axioms','archive_batch','original_receipt'])]:
 with (P/n).open('w') as o:w=csv.writer(o,delimiter='\t',lineterminator='\n');w.writerow(h);w.writerows(rs)
text='lane\tnew_pairs\tstrict_s\taudit_s\tK_s\tguard_wait_event_sum_s\tguard_hold_sum_s\tstrict_peakKiB\taudit_peakKiB\tK_peakKiB\n'
for m,u in sorted(sums.items()):text+=m+'\t'+str(u[0])+'\t'+'\t'.join(f'{x:.3f}' for x in u[1:6])+'\t'+'\t'.join(map(str,u[6:]))+'\n'
U=[sum(u[i] for u in sums.values()) for i in range(6)]+[max(u[i] for u in sums.values()) for i in range(6,9)];text+='TOTAL\t'+str(U[0])+'\t'+'\t'.join(f'{x:.3f}' for x in U[1:6])+'\t'+'\t'.join(map(str,U[6:]))+'\n';(P/'Operations/MEASURED-SUMMARY.txt').write_text(text);print(text)
