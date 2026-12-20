"""Generate an isolated Lean arithmetic receipt for the historical residual.
No geometry imported: checked branch statistics are not a GridSpan theorem."""
from pathlib import Path
import sys,csv
drive,pairs,out=map(Path,sys.argv[1:])
hist={(int(q['a']),int(q['b'])) for q in csv.DictReader((drive/'ThirdCenteredAndG29Singleton74/FINITE-NEGATIVE-387.tsv').open(),delimiter='\t')}
def tab(n):
    return {(int(a),int(b)) for a,b in (ln.split() for ln in (pairs/n).read_text().splitlines()[1:])}
olds=tab('covered223.tsv'); remain=tab('residual160.tsv')
wing={(13,27),(14,49),(15,31),(18,37)}
assert len(hist)==387 and len(olds)==223 and len(remain)==160 and len(wing)==4
assert hist==olds|remain|wing
def mask(data):
  return '#['+', '.join(str(sum(1<<b for a,b in data if a==i)) for i in range(116))+']'
items=',\n  '.join(f'({a},{b})' for a,b in sorted(hist))
src="""import Lean

namespace RectangularH3.ThirdGapRecovered

def historicalNegative : List (Nat × Nat) := [
  $ITEMS
]

def actualMasks : Array Nat := $ACTUAL
def remainingMasks : Array Nat := $REMAINING

def hit (A : Array Nat) (a b : Nat) : Bool := (A[a]?.getD 0).testBit b
def wingScope (a b : Nat) : Bool := decide (13 ≤ a ∧ a ≤ 24 ∧ b ≤ 64)
def matchResidue (a b : Nat) : Bool :=
  let d := 2*(a+b)-1
  let r := a*b%d
  decide (r ≤ 2 ∨ r+1=d)

def exactGate (q : Nat × Nat) : Bool :=
  let (a,b) := q
  let A := hit actualMasks a b
  let R := hit remainingMasks a b
  let W := wingScope a b
  (A || R || W) && !(A && R) && !(A && W) && !(R && W) && !matchResidue a b

set_option maxRecDepth 30000 in
theorem historical_negative_partition : historicalNegative.all exactGate = true := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem historical_negative_counts :
    historicalNegative.length = 387 ∧
    (historicalNegative.filter (fun q => hit actualMasks q.1 q.2)).length = 223 ∧
    (historicalNegative.filter (fun q => hit remainingMasks q.1 q.2)).length = 160 ∧
    (historicalNegative.filter (fun q => wingScope q.1 q.2)).length = 4 := by
  decide +kernel

#print axioms historical_negative_partition
#print axioms historical_negative_counts
end RectangularH3.ThirdGapRecovered
""".replace('$ITEMS',items).replace('$ACTUAL',mask(olds)).replace('$REMAINING',mask(remain))
out.write_text(src)
