import re, subprocess, time
from pathlib import Path
p=Path('/tmp/h3-conn')
def good(n):
 return all((q:=p/'logs'/(n+e)).exists() and 'exit=0' in q.read_text() for e in ('.strict','.kernel'))
def already():
 passed={9,24,115}
 for q in (p/'src').glob('ThirdNegativeAuditA*To*.lean'):
  if good(q.stem):
   s=re.search(r'\(\[([\d ,]+)\] : List Nat\)',q.read_text())[1];passed.update(map(int,s.split(',')))
 return passed
tasks=[list(range(a,min(115,a+4))) for a in range(70,115,4)]
while tasks:
 xs=sorted(set(tasks.pop(0))-already())
 if not xs:continue
 l,h=xs[0],xs[-1];base=f'ThirdNegativeFastRows{l}To{h}'
 if good(base):continue
 (p/'src'/f'{base}.lean').write_text(f'''import ThirdNegativeFastRow
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 24000
set_option maxHeartbeats 25000000

theorem fastRows{l}To{h} : ({xs} : List Nat).all fastRowMatches = true := by decide +kernel

theorem fastAuditedRows{l}To{h} : ({xs} : List Nat).all rowMatches = true := by
  simpa only [fastRowMatches_eq] using fastRows{l}To{h}

#print axioms fastAuditedRows{l}To{h}
end RectangularH3.ThirdNegativeArithmetic
''')
 r=subprocess.run(['bash','/tmp/replay-g29-607.sh',base])
 if r.returncode==51:
  tasks.insert(0,xs);time.sleep(12);continue
 if r.returncode and len(xs)>1:
  k=len(xs)//2;tasks[:0]=[xs[:k],xs[k:]];continue
 if r.returncode:raise SystemExit(r.returncode)
 print('PASS',xs,flush=True)
