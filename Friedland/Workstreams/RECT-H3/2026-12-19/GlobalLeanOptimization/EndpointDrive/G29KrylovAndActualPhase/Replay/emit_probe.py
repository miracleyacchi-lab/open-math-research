import json
import sys
from pathlib import Path
p=Path(sys.argv[1])
d=json.loads(p.read_text())
n=len(d['recipe']); mod=1009; cap=0
rr=[[] for i in range(n)]
for i,j,c in d['entries']:
    rr[i].append(j+4096*(int(c)*d['D'][j]%mod))
length=max(map(len,rr))
def pack(values,bits):return sum(v<<(bits*i) for i,v in enumerate(values))
w=d['v']
out='''
import G29KrylovStream
namespace RectangularH3.Krylov.Pilot01
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

def digit (w i : ℕ) : ℕ := (w >>> (i*10)) % 1024

def rowDot (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, w =>
    if w = 0 then 0 else
      let e := w % 4194304
      let j := e % 4096
      let z := e / 4096
      z * digit v j + rowDot v fuel (w >>> 22)

'''
out+=f'def tape : List ℕ := [{",".join(hex(pack(x,22)) for x in rr)}]\n'
out+=f'def rawObserver : ℕ := {hex(pack([j+4096*u for j,u in enumerate(d["u"]) if u],22))}\n'
out+=f'def initial : ℕ := {hex(pack(w,10))}\n'
out+=f'def sparseStep (v : ℕ) : ℕ := tape.foldr (fun r s => rowDot v {length} r % 1009 + (s <<< 10)) 0\n'
out+='def observe (w : ℕ) : ℕ := rowDot w 2208 rawObserver % 1009\n'
def dot(x,v):
    return sum((e//4096)*v[e%4096] for e in x)%mod
for i in range(4): w=[dot(x,w) for x in rr]
out+=f'def end4 : ℕ := {hex(pack(w,10))}\n'
out+=f'theorem checked_first_four : checkChain sparseStep observe initial {d["moments"][:4]} = some end4 := by decide +kernel\n'
out+='#print axioms checked_first_four\nend RectangularH3.Krylov.Pilot01\n'
Path(sys.argv[2]).write_text(out.lstrip())
print('max entries per row',length,'source bytes',len(out.encode()))
