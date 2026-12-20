from pathlib import Path
import re,sys
w=Path(sys.argv[1])
for mod in sys.argv[2:]:
 p=w/'src'/f'{mod}.lean'
 s=p.read_text().replace('import Lean.Elab.Tactic.Omega','import Lean.Elab.Tactic.Omega\nimport Mathlib.Tactic.FinCases\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 12000000')
 s=s.replace(' := by\n  decide +kernel\n',' := by\n  ext i j\n  revert j\n  fin_cases i <;> decide +kernel\n')
 s=s.replace('≠ 0 := by\n  ext i j\n  revert j\n  fin_cases i <;> decide +kernel','≠ 0 := by\n  decide +kernel')
 (w/'src'/f'{mod}Rows.lean').write_text(s)
