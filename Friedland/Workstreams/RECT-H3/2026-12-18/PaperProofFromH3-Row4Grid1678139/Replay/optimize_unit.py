#!/usr/bin/env python3
"""Replace exhaustive per-column unit tags with one list equality per unit seat."""
from pathlib import Path
import re,sys
src,dst=map(Path,sys.argv[1:])
s=src.read_text()
pat=r'  have hall : ∀ q : Fin \d+, some \(unitLabel i\)\[q.val\]! = \(rawLabels \(unitSeat i\)\)\[q.val\]! := by\n    fin_cases i <;> decide \+kernel\n  exact hall j'
new='''  have hlist : rawLabels (unitSeat i) = (unitLabel i).map some := by
    fin_cases i <;> decide +kernel
  rw [hlist]
  have hm : j.val < ((unitLabel i).map some).length := by
    simpa only [List.length_map] using hj
  rw [getElem!_pos ((unitLabel i).map some) j.val hm, List.getElem_map, getElem!_pos (unitLabel i) j.val hj]'''
s,n=re.subn(pat,new,s)
assert n==1
dst.write_text(s)
