from pathlib import Path
import io, runpy
from contextlib import redirect_stdout
o=Path(__file__).parent
with redirect_stdout(io.StringIO()):
    a=runpy.run_path(str(o/'g29_one_target_check.py'))
rec=a['rec']; M=a['M']; d=a['d']; ell=a['ell']
groups=[[] for _ in M]
for g, ls in enumerate(rec):
    load=[0]*ell[g]
    for i,js in ls:
        coord=sorted(range(ell[g]),key=lambda v:(load[v],v))[:len(js)]
        groups[i].append((g,js[0],coord))
        for j in coord: load[j]+=1+d[i]
for i in range(25):groups[i].sort(key=lambda grp:grp[1])
fmt=lambda ls:'#[ '+', '.join(map(str,ls))+' ]'
out=r'''import Init
namespace RectangularH3.G29OneTarget
structure Group where
  receiver : Nat
  start : Nat
  coords : Array Nat

def L : Nat := 25+47-2
def c : Nat := L+5
def E : Nat := 25*47*L/(L+c)
def r : Nat := 25*47-E
def M (i : Nat) : Nat := r/25+(i+1)*(r%25)/25-i*(r%25)/25
def next (i : Nat) : Nat := (i+1)%25
def prev (i : Nat) : Nat := (i+24)%25
def K (g : Nat) : Nat := 47-M g
def d (i : Nat) : Nat := M i+M (next i)-47
def ell (g : Nat) : Nat := c-47-d (prev g)
def N (g : Nat) : Nat := r-47-d (prev g)
def X (g : Nat) : Nat := K g*ell g-N g

def roster : Array (Array Group) := #[
'''
out+=',\n'.join('  #[ '+', '.join('⟨'+str(g)+','+str(j)+','+fmt(coords)+'⟩' for g,j,coords in ls)+' ]' for ls in groups)
out+=r'''
]

def unique : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && unique xs

def donorOK (i : Nat) : Bool :=
  let A := roster[i]!
  let labels := A.toList.flatMap fun G => List.range' G.start G.coords.size
  decide (labels = List.range (M i)) &&
  A.all (fun G =>
    decide (G.receiver<25 ∧ G.receiver≠i ∧ G.receiver≠next i ∧
       d i+1≤G.coords.size ∧ G.coords.size≤ell G.receiver ∧ K G.receiver≤M (next i)) &&
    G.coords.all (fun v => decide (v<ell G.receiver)) && unique G.coords.toList)

def receiverItems (g : Nat) : List (Nat × Nat) :=
  (List.range 25).flatMap fun i =>
    roster[i]!.toList.flatMap fun G =>
      if G.receiver=g then G.coords.toList.map fun v => (v,d i) else []

def receiverOK (g : Nat) : Bool :=
  let I := receiverItems g
  let loads := (List.range (ell g)).map fun v =>
    ((I.filter fun t => t.1 == v).map fun t => 1+t.2).sum
  decide (0<X g ∧ X g≤(I.map Prod.snd).sum ∧ I.length≤N g ∧
    K g*ell g-loads.sum≤N g-I.length) &&
  loads.all (fun z => decide (z≤K g))

theorem fixed_counts :
    L = 70 ∧ c = 75 ∧ E = 567 ∧ r = 608 ∧
    ((List.range 25).map M).sum = r ∧
    (roster.toList.map Array.size).sum = 60 ∧
    (((List.range 25).map fun i => (M i) * (d i)).sum) = 1000 ∧
    ((List.range 25).map X).sum = 965 := by
  decide +kernel
#print axioms fixed_counts
end RectangularH3.G29OneTarget
'''
(o/'Source/G29OneTargetAllocationData.lean').write_text(out)
for j in range(5):
    f=f'G29OneTargetAllocation{j}'
    (o/'Source'/f'{f}.lean').write_text(f'''import G29OneTargetAllocationData
namespace RectangularH3.G29OneTarget
set_option maxRecDepth 8000
theorem checked_{j} :
    (List.range' {5*j} 5).all donorOK = true ∧
    (List.range' {5*j} 5).all receiverOK = true := by
  decide +kernel
#print axioms checked_{j}
end RectangularH3.G29OneTarget
''')
(o/'QUEUE').write_text('G29OneTargetAllocationData\n'+''.join(f'G29OneTargetAllocation{j}\n' for j in range(5)))
