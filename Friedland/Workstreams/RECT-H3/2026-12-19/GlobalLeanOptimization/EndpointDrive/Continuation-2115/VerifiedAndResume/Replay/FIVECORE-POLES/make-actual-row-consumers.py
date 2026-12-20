import sys,re
from pathlib import Path
w=Path(sys.argv[1])
for m in sys.argv[2:]:
 src=(w/'src'/(m+'.lean')).read_text()
 ns='RectH3.Generated.'+m
 a=f'import FiveCorePolesModularRank\nimport {m}\nimport Lean.Elab.Tactic.Omega\n\nnamespace {ns}\nopen RectangularH3.FiveCorePoles\n'
 for i,h,n,off in re.findall(r'def rowMap(\d+) : Matrix \(Fin (\d+)\) \(Fin (\d+)\) \(ZMod 1009\) :=\n  fun z v => \(targetF z ⟨(\d+)\+v.val, by omega⟩ : ZMod 1009\)',src):
  a+=f'''
def actualRow{i}Int : Matrix (Fin {h}) (Fin {n}) ℤ :=
  fun z v => targetF z ⟨{off}+v.val, by omega⟩

theorem actualRow{i}_inj :
    Function.Injective (actualRow{i}Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap{i}CertCols = id := by decide +kernel
  have h := rowMap{i}CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow{i}Int rowMap{i}CertRows rowMap{i}CertInv h

#print axioms actualRow{i}_inj
'''
 if not 'actualRow0_inj' in a:raise RuntimeError(m)
 a+='\nend '+ns+'\n'
 (w/'src'/(m+'ActualRowMaps.lean')).write_text(a)
