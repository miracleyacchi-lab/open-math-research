"""Emit exact validators for a first temporal batch, not a rank assertion."""
import sys,json
from pathlib import Path
d=json.loads(Path(sys.argv[1]).read_text())
n=d['n']; m=d['batch']; B=1<<32
def array(name,ls):
    return f'def {name} : Array Nat := #[{",".join(ls)}]\n'
def pack(row):
    return hex(sum((j+(a<<12))<<(22*k) for k,(j,a) in enumerate(row)))
def mask(m,k):return sum(((1<<k)-1)<<(32*i) for i in range(m))
s=f'''import G29KrylovTemporal

namespace RectangularH3.Krylov.TemporalPilot01L
set_option maxRecDepth 32000
set_option maxHeartbeats 26000000

def n : Nat := {n}
def ell : Nat := {m}
def B : Nat := 2^32
def lim : Nat := B^ell
def stateMask : Nat := {hex(mask(m+1,10))}
def quotientMask : Nat := {hex(mask(m,22))}
def obsMoments : Nat := {d['observer']}
def obsCarry : Nat := {d['observer_carry']}
'''
s+=array('sparse',[pack(row) for row in d['rows']])+array('states',d['state_t'])+array('carry',d['carry'])
s+=array('u',list(map(str,d['u'])))+array('firstState',list(map(str,d['start'])))+array('lastState',list(map(str,d['end'])))
s+=f'''
def X (j : Nat) : Nat := states[j]! % lim

def rowMass : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w => if w=0 then 0 else
      let d := w % 4194304
      (d / 4096) * X (d % 4096) + rowMass fuel (w >>> 22)

def rowOK (i : Nat) : Bool := decide
    (rowMass {max(map(len,d['rows']))} sparse[i]! = states[i]! / B + 1009*carry[i]!
     ∧ states[i]! &&& stateMask = states[i]!
     ∧ carry[i]! &&& quotientMask = carry[i]!
     ∧ states[i]!%B=firstState[i]!
     ∧ states[i]!/lim=lastState[i]!)

def obsOK : Bool := decide
  ((List.range n).foldl (fun a j => a+u[j]!*X j) 0 = obsMoments+1009*obsCarry ∧
    obsCarry &&& quotientMask = obsCarry ∧ obsMoments &&& (stateMask % lim) = obsMoments)

theorem packed_input_lengths :
    sparse.size=n ∧ states.size=n ∧ carry.size=n ∧ u.size=n ∧ firstState.size=n ∧ lastState.size=n := by
  decide +kernel

theorem checked_observer : obsOK = true := by decide +kernel

theorem checked_rows : (List.range n).all rowOK = true := by decide +kernel

#print axioms packed_input_lengths
#print axioms checked_observer
#print axioms checked_rows
end RectangularH3.Krylov.TemporalPilot01L
'''
Path(sys.argv[2]).write_text(s)
print('Lean source bytes',len(s.encode()),'largest sparse row',max(map(len,d['rows'])))
