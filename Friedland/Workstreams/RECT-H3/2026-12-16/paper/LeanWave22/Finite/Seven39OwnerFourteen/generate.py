from pathlib import Path
import re
import sys
src=Path(sys.argv[1])
owner=13
pref=f'GF3Wide73940Owner{owner}'
files=[f'{pref}C{i}.lean' for i in range(7)]+[f'{pref}End.lean']
imports=[]; bodies=[]
for name in files:
    txt=(src/name).read_text()
    for m in re.findall(r'^import (\w+)\s*$', txt, flags=re.M):
        if m not in [Path(n).stem for n in files] and m not in imports:
            imports.append(m)
    txt=re.sub(r'^import \w+\s*$', '',txt,flags=re.M).strip()
    if name.endswith('End.lean'):
        for thm in ('raw_sec','link_id99','owner_section','actual_owner_fills'):
            exp=r'\n(theorem '+thm+r'\b.*?)(?=\n(?:theorem |#print|end ))'
            txt,n=re.subn(exp,'\n',txt,flags=re.S)
            assert n==1,thm
            txt=txt.replace(f'#print axioms {thm}\n','')
        txt=re.sub(r'checkedRel (relarm\d+) \(by omega\) (\S+|\(by omega\)) j.isLt',
                   r'checkedOwnerArmWindow \1 (by omega) \2 i.isLt',txt)
        txt=txt.replace('checkedRel relflat','checkedFlatWindows relflat')
        pos=txt.index('theorem raw_qArm')
        end=txt.index('theorem raw_zero',pos)
        proof=['theorem raw_qArm : matrix q 143 273 * matrix A 273 46 = matrix G 143 46 := by','  apply mul_of_rows','  intro i','  have hi := i.isLt']
        for j in range(0,128,16):
            proof.extend([f'  by_cases h{j} : i.val < {j+16}',f'  · exact checkedRows qArmPart{j} (by omega) h{j}'])
        proof.append('  exact checkedRows qArmPart128 (by omega) (by omega)')
        txt=txt[:pos]+'\n'.join(proof)+'\n\n'+txt[end:]
    else:
        txt=re.sub(r'^theorem (sec\d+|id99\d+).*\n','',txt,flags=re.M)
        txt=re.sub(r'verifyRel A \(armsN x y 7 39 \d+\) 46 ',f'verifyOwnerArmWindow A x y {owner} ',txt)
        txt=txt.replace('verifyRel J (flatN G S 46) 145 ','checkFlatWindows J G S 46 99 ')
        if name.endswith('C2.lean'):
            txt=re.sub(r'^theorem qArm\d+.*\n?', '',txt,flags=re.M)
            ps=[f'theorem qArmPart{i} : checkRows q A G 273 {i} {min(16,143-i)} = true := by kernel_bool_refl' for i in range(0,143,16)]
            j=txt.rfind('\nend ')
            assert j>0
            txt=txt[:j]+'\n'+'\n'.join(ps)+txt[j:]
    bodies.append(txt)
imports.append('FastOwnerWindows')
print('\n'.join('import '+m for m in imports))
print('\n\n'.join(bodies))
print(f"""namespace RectangularH3.Packed3Fast.{pref}
open GF3Wide
theorem actual_weak_owner{owner} :
    ∃ (S₁ : Mat 143 99) (B₁ : Mat 145 143),
      matrix H 99 143 *
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨{owner},by decide⟩ : Fin 130)) = 0 ∧
      flatCols
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨{owner},by decide⟩ : Fin 130)) S₁ * B₁ = 1 := by
  rw [actual_project]
  exact ⟨matrix S 143 99,matrix B 145 143,owner_zero,owner_full⟩
#print axioms actual_weak_owner{owner}
end RectangularH3.Packed3Fast.{pref}""")
