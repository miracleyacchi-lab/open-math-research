from pathlib import Path
from hashlib import sha256
from sys import argv
from math import gcd
from collections import Counter
src,dst=map(Path,argv[1:])
data=src.read_bytes()
assert sha256(data).hexdigest()=='7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6'
rows=[]
for line in data.splitlines():
    q=line.split()
    a,b,E,l,h,x=map(int,q[:6])
    if a<13 or q[6] in {b'normal',b'positive',b'divisible'}:continue
    L=a+b-2;r=a*b-E
    for c in range(max(l,L+5,x+1),h+1):
        g=gcd(c,r)
        T,v=r//g,c//g
        assert v in (2,3,4) and E==a*b*L//(L+c) and T<a
        rows.append((a,b,c,r,T,v,int(r%a==0 or r%b==0)))
assert len(rows)==len({q[:3] for q in rows})==638
assert Counter(q[5] for q in rows)=={2:275,3:250,4:113}
assert sum(q[-1] for q in rows)==28
(dst/'tail638.tsv').write_text('a b c r T v divisor\n'+''.join(' '.join(map(str,q))+'\n' for q in rows))
items=',\n  '.join('('+', '.join(map(str,q[:3]))+')' for q in rows if q[-1])
text="""import CenteredDivisibleReduce

namespace RectangularH3.LowDeficit.ThirdReducedTail

def recordedDivisorTail : List (Nat × Nat × Nat) := [
  $ITEMS
]

def admissible (q : Nat × Nat × Nat) : Bool :=
  let (a,b,c) := q
  decide (4 ≤ a ∧ a ≤ b ∧ b < c ∧ c < (a-1)*(b-1) ∧ L a b ≤ c ∧
    (a ∣ expected a b c ∨ b ∣ expected a b c))

theorem recordedDivisorTail_ok : recordedDivisorTail.all admissible = true := by
  decide +kernel

theorem grid_of_mem_recorded_divisor_tail {a b c : Nat}
    (h : (a,b,c) ∈ recordedDivisorTail) : GridSpan a b c (expected a b c) := by
  have hc := List.all_eq_true.mp recordedDivisorTail_ok (a,b,c) h
  have hh : 4 ≤ a ∧ a ≤ b ∧ b < c ∧ c < (a-1)*(b-1) ∧ L a b ≤ c ∧
    (a ∣ expected a b c ∨ b ∣ expected a b c) := of_decide_eq_true hc
  exact Centered.grid_without_masks_if_divisible ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    hh.2.2.2.2.1 hh.2.2.2.2.2

#print axioms grid_of_mem_recorded_divisor_tail
end RectangularH3.LowDeficit.ThirdReducedTail
"""
(dst/'ThirdReducedDivisor28.lean').write_text(text.replace('$ITEMS',items))
