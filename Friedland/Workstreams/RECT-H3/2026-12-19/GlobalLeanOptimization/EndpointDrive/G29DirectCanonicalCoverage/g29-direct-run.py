import argparse,subprocess,re,time
from pathlib import Path
cli=argparse.ArgumentParser()
for x in ('bank','row','height','from_col','until_col'):
 cli.add_argument(x,type=int)
args=cli.parse_args()
p=Path('/tmp/h3-conn/logs')
def complete(s):
 return all((q:=p/(s+x)).exists() and 'exit=0' in q.read_text() for x in ('.strict','.kernel'))
def say(*s): print(time.strftime('%H:%M:%S UTC',time.gmtime()),*s,flush=True)
cols=[args.from_col]+[v for v in range(0,1104,46) if args.from_col<v<args.until_col]+[args.until_col]
pending=[(args.row,b,args.height,e-b) for b,e in zip(cols,cols[1:])]
tags=('Numeric','Factors','Read','Final','Canonical')
while pending:
 a,b,m,n=pending.pop(0)
 base=f'G29DirectTile{args.bank}A{a}B{b}M{m}N{n}'
 if all(complete(base+tag) for tag in tags):continue
 say('RUN',a,b,m,n)
 subprocess.run(['python','/tmp/g29-direct-tile.py',*map(str,[args.bank,a,b,m,n])],check=True)
 need=[base+t for t in tags if not complete(base+t)]
 qr=subprocess.run(['bash','/tmp/replay-g29-607.sh',*need])
 if qr.returncode==51:
  say('DEFER',a,b,m,n); pending.insert(0,(a,b,m,n)); time.sleep(15);continue
 if qr.returncode:
  data='\n'.join(q.read_text() for tag in tags for ext in ('.log','.kernel.log','.strict','.kernel')
      if (q:=p/(base+tag+ext)).exists())
  if re.search(r'memory_exception|excessive memory|exit=-6|exit=124|maximum (recursion depth|heartbeats)',data,re.I):
   if n>1:
    s=n//2; pending[:0]=[(a,b,m,s),(a,b+s,m,n-s)]
   elif m>1:
    s=m//2;pending[:0]=[(a,b,s,n),(a+s,b,m-s,n)]
   else:raise SystemExit(1)
   say('SPLIT',a,b,m,n);continue
  say('BLOCKED',a,b,m,n);raise SystemExit(qr.returncode)
 say('PASS',a,b,m,n)
say('COMPLETE')
