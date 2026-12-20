"""Same batch arithmetic; big natural tapes avoid kernel array traversal."""
import json,sys
from pathlib import Path
x=json.loads(Path(sys.argv[1]).read_text())
n=x['n'];m=x['batch']
width=max(map(len,x['rows']))*22
def pack(xs,bits):
 assert all(0<=v<1<<bits for v in xs)
 return hex(sum(v<<(bits*i) for i,v in enumerate(xs)))
def read_int(s): return int(s,16)
def mask(m,k):return sum(((1<<k)-1)<<(32*i) for i in range(m))
def encrow(row):return sum((j+(a<<12))<<(22*i) for i,(j,a) in enumerate(row))
tag=Path(sys.argv[2]).stem
s=f'''import G29KrylovTemporal
namespace RectangularH3.Krylov.{tag}
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
def n : Nat := {n}
def ell : Nat := {m}
def B : Nat := 2^32
def lim : Nat := B^ell
def stateMask : Nat := {hex(mask(m+1,10))}
def carryMask : Nat := {hex(mask(m,22))}
def momentsPacked : Nat := {x['observer']}
def observerCarry : Nat := {x['observer_carry']}
def readTape (t w i : Nat) : Nat := (t >>> (w*i)) % 2^w
'''
for label,data,bits in [
 ('row',list(map(encrow,x['rows'])),width),
 ('state',list(map(read_int,x['state_t'])),32*(m+1)),
 ('carry',list(map(read_int,x['carry'])),32*m),
 ('obs',x['u'],10),('first',x['start'],10),('last',x['end'],10)]:
 s+=f'def {label}Tape : Nat := {pack(data,bits)}\n'
 s+=f'def get{label.capitalize()} (i : Nat) : Nat := readTape {label}Tape {bits} i\n'
s+=f'''
def X (j : Nat) : Nat := getState j % lim
def rowMass : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w => if w=0 then 0 else
      let d := w % 4194304
      (d / 4096) * X (d % 4096) + rowMass fuel (w >>> 22)
def rowOK (i : Nat) : Bool := decide
    (rowMass {width//22} (getRow i) = getState i / B + 1009*getCarry i
     ∧ getState i &&& stateMask = getState i
     ∧ getCarry i &&& carryMask = getCarry i
     ∧ getState i%B=getFirst i
     ∧ getState i/lim=getLast i)
def obsOK : Bool := decide
  ((List.range n).foldl (fun a j => a+getObs j*X j) 0 = momentsPacked+1009*observerCarry ∧
    observerCarry &&& carryMask = observerCarry ∧ momentsPacked &&& (stateMask%lim) = momentsPacked)
theorem checked_observer : obsOK=true := by decide +kernel
theorem checked_rows : (List.range n).all rowOK=true := by decide +kernel
#print axioms checked_observer
#print axioms checked_rows
end RectangularH3.Krylov.{tag}
'''
Path(sys.argv[2]).write_text(s)
