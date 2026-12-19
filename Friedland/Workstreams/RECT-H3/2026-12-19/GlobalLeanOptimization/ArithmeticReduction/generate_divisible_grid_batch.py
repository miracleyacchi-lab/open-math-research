#!/usr/bin/env python3
"""Select a certified subcatalogue; Lean checks every emitted row."""
from pathlib import Path
from math import isqrt
import sys
rows=[]
for a in range(25,48):
 for b in range(a,4*a):
    L=a+b-2
    t0=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
    for t in range(t0+1,L-5):
        c=L+t
        R=(a*b*c+(L+c)-1)//(L+c)
        E=a*b-R
        j=1
        while j+1<a and (j+1)*(L-j)<=E:j+=1
        if E>j*L and (R%a==0 or R%b==0): rows.append((a,b,c))
assert len(rows)==1162 and len(set(rows))==1162
lines=['import CenteredDivisibleReduce','','namespace RectangularH3.Centered.DivisibleCatalogue',
'set_option maxRecDepth 12000','set_option maxHeartbeats 10000000','',
'''def checkRow (t : ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c) := t
  decide (4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧
    L a b≤c ∧ (a ∣ expected a b c ∨ b ∣ expected a b c))

theorem grid_of_checkRow (t : ℕ × ℕ × ℕ) (h : checkRow t = true) :
    GridSpan t.1 t.2.1 t.2.2 (expected t.1 t.2.1 t.2.2) := by
  obtain ⟨a,b,c⟩ := t
  change decide (4≤a ∧ a≤b ∧ b<c ∧ c<(a-1)*(b-1) ∧
    L a b≤c ∧ (a ∣ expected a b c ∨ b ∣ expected a b c))=true at h
  obtain ⟨ha,hab,hbc,hc,hl,hd⟩ := of_decide_eq_true h
  exact grid_without_masks_if_divisible ⟨ha,hab,hbc,hc⟩ hl hd
''']
chunks=[rows[i:i+100] for i in range(0,len(rows),100)]
for i,chunk in enumerate(chunks):
 now=f'data{i:02d}'
 lines += [f'def {now} : List (ℕ × ℕ × ℕ) :=', '  ['+', '.join(f'({a},{b},{c})' for a,b,c in chunk)+']',
  f'theorem check{i:02d} : {now}.all checkRow = true := by decide +kernel','']
allchunks=[f'data{i:02d}' for i in range(len(chunks))]
lines += ['def data : List (ℕ × ℕ × ℕ) := '+' ++ '.join(allchunks),
          '', 'theorem covered (t : ℕ × ℕ × ℕ) (ht : t ∈ data) :',
          '    GridSpan t.1 t.2.1 t.2.2 (expected t.1 t.2.1 t.2.2) := by',
          '  apply grid_of_checkRow',
          '  apply List.all_eq_true.mp _ t ht',
          '  simp only [data, List.all_append, '+', '.join(f'check{i:02d}' for i in range(len(chunks)))+', Bool.and_self]',
          '', '#print axioms covered', 'end RectangularH3.Centered.DivisibleCatalogue']
Path(sys.argv[1]).write_text("\n".join(lines)+"\n")
