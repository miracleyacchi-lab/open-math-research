from pathlib import Path
import csv,gzip,collections,hashlib,subprocess,tarfile,io
R=Path('h3-migration-1716/P50-Bulk')
G=['git','--git-dir='+str(R/'store.git')]
sha=lambda b:hashlib.sha256(b).hexdigest()
A={x['archive']:x for x in csv.DictReader((R/'ARCHIVES.tsv').open(),delimiter='\t') if x['status']=='exact'}
parts=collections.defaultdict(list)
for x in csv.DictReader((R/'VERIFIED-PARTS.tsv').open(),delimiter='\t'):
 if x['archive'] in A:parts[x['archive']].append(x)
p=R/'ALL-ARCHIVE-MEMBERS.tsv.gz'
count=0
with gzip.open(p,'wt',encoding='utf8',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['sha256','commit','archive','member','bytes'])
 for a,rows in parts.items():
  bs=[]
  unique={x['part']:x for x in rows}
  for part,x in sorted(unique.items()):
   b=subprocess.check_output(G+['cat-file','blob',x['git_blob']])
   assert sha(b)==x['sha256'],part;bs.append(b)
  z=b''.join(bs);assert sha(z)==A[a]['sha256'],a
  with tarfile.open(fileobj=io.BytesIO(z)) as t:
   for m in t:
    if not m.isfile():continue
    b=t.extractfile(m).read();w.writerow([sha(b),A[a]['commit'],a,m.name,len(b)]);count+=1
print('archives',len(parts),'members',count)
