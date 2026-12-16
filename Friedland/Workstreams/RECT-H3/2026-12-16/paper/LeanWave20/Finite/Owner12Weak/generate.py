import re
import sys
from pathlib import Path
base=Path(sys.argv[1])
prefix='GF3Wide73940Owner12'
files=[f'{prefix}C{i}.lean' for i in range(2,7)]+[f'{prefix}End.lean']
imports=[]; bodies=[]
for n in files:
    txt=(base/n).read_text()
    for m in re.findall(r'^import (\w+)\s*$',txt,flags=re.M):
        if m not in [Path(f).stem for f in files] and m not in imports:
            imports.append(m)
    txt=re.sub(r'^import \w+\s*$', '', txt,flags=re.M).strip()
    if n.endswith('End.lean'):
        txt=re.sub(r'checkedOwnerArmWindow (relarm(?:0|40|80|120|160)) \(by omega\) (h\d+) i.isLt',r'checkedRel \1 (by omega) \2 j.isLt',txt)
    if n.endswith('C2.lean'):
        txt=re.sub(r'^theorem qArm\d+.*\n?', '',txt,flags=re.M)
        checks=[f'theorem qArmPart{i} : checkRows q A G 273 {i} {min(16,143-i)} = true := by kernel_bool_refl' for i in range(0,143,16)]
        pos=txt.rfind('\nend ')
        assert pos>0
        txt=txt[:pos]+'\n'+'\n'.join(checks)+txt[pos:]
    if n.endswith('End.lean'):
        pos=txt.index('theorem raw_qArm')
        end=txt.index('theorem raw_zero',pos)
        proof=['theorem raw_qArm : matrix q 143 273 * matrix A 273 46 = matrix G 143 46 := by','  apply mul_of_rows','  intro i','  have hi := i.isLt']
        for j in range(0,128,16):
            proof.extend([f'  by_cases h{j} : i.val < {j+16}',f'  · exact checkedRows qArmPart{j} (by omega) h{j}'])
        proof.append('  exact checkedRows qArmPart128 (by omega) (by omega)')
        txt=txt[:pos]+'\n'.join(proof)+'\n\n'+txt[end:]
    bodies.append(txt)
print('\n'.join('import '+m for m in imports))
print('\n\n'.join(bodies))
print("""namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
open GF3Wide
theorem actual_weak_owner12 :
    ∃ (S₁ : Mat 143 99) (B₁ : Mat 145 143),
      matrix H 99 143 *
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨12,by decide⟩ : Fin 130)) = 0 ∧
      flatCols
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨12,by decide⟩ : Fin 130)) S₁ * B₁ = 1 := by
  rw [actual_project]
  exact ⟨matrix S 143 99,matrix B 145 143,owner_zero,owner_full⟩
#print axioms actual_weak_owner12
end RectangularH3.Packed3Fast.GF3Wide73940Owner12""")
