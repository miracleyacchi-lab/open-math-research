from pathlib import Path
import subprocess,time
p=Path('/tmp/h3-conn'); queued=[list(range(i,min(115,i+4))) for i in range(10,115,4)]
queued=[[i for i in xs if i !=24] for xs in queued]
def good(n):return all((f:=p/'logs'/(n+e)).exists() and 'exit=0' in f.read_text() for e in ('.strict','.kernel'))
while queued:
 xs=queued.pop(0);a,b=xs[0],xs[-1];name=f'ThirdNegativeAuditA{a}To{b}'
 if good(name):continue
 src=p/'src'/(name+'.lean')
 src.write_text(f'''import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows{a}To{b} : ({xs} : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows{a}To{b}
end RectangularH3.ThirdNegativeArithmetic
''')
 r=subprocess.run(['bash','/tmp/replay-g29-607.sh',name])
 if r.returncode==51:queued.insert(0,xs);time.sleep(8)
 elif r.returncode:
  if len(xs)>1:
   k=len(xs)//2; queued[:0]=[xs[:k],xs[k:]]
  else:raise SystemExit(r.returncode)
 else: print('ROWS',xs,flush=True)
print('COMPLETE',flush=True)
