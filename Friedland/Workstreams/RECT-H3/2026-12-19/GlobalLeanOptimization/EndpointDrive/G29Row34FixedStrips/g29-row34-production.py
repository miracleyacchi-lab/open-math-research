import subprocess, re, sys, time
from pathlib import Path
p=Path('/tmp/h3-conn/logs')
def good(m):
 return all((q:=p/(m+x)).exists() and 'exit=0' in q.read_text() for x in ('.strict','.kernel'))
todo=[(46*i,46 if i<23 else 45) for i in range(24) if i not in (0,2)]
# Reuse the published first four columns of the second 46-column block.
todo[0:1]=[(50,42)]
while todo:
 b,w=todo.pop(0)
 name=f'G29Row34Strip{b}N{w}'
 if all(good(name+tag) for tag in ('Numeric','Final')):continue
 print(time.strftime('%H:%M:%S UTC',time.gmtime()),'RUN',b,w,flush=True)
 z=subprocess.run(['python','/tmp/g29-row34-strips.py',str(b),str(w)])
 if z.returncode:sys.exit(z.returncode)
 mods=[name+tag for tag in ('Numeric','Final') if not good(name+tag)]
 z=subprocess.run(['bash','/tmp/replay-g29-607.sh',*mods])
 if z.returncode==51:todo.insert(0,(b,w));time.sleep(15);continue
 if z.returncode:
  logs='\n'.join(f.read_text() for tag in ('Numeric','Final') for ext in ('.log','.strict','.kernel','.kernel.log') if (f:=p/(name+tag+ext)).exists())
  if w>1 and re.search(r'exit=-6|exit=124|memory_exception|excessive memory|maximum (?:recursion depth|heartbeats)',logs,re.I):
   m=w//2; todo=[(b,m),(b+m,w-m)]+todo
   print('SPLIT',b,w,flush=True);continue
  print('BLOCKED',b,w,flush=True);sys.exit(z.returncode)
 print('PASS',b,w,flush=True)
print('COMPLETE',flush=True)
