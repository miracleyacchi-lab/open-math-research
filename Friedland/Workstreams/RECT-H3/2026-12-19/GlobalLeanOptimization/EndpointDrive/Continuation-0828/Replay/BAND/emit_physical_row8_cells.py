from pathlib import Path
p=Path(__file__).parent/'src'; base=(p/'BandWindow0PhysicalRow8Cell0.lean').read_text()
for j in range(1,34):
 f=p/f'BandWindow0PhysicalRow8Cell{j}.lean'
 if not f.exists():
  f.write_text(base.replace('row8_col0',f'row8_col{j}').replace('(0 : Fin 34)',f'({j} : Fin 34)'))
f=p/'BandWindow0PhysicalCRow8Merge.lean'
f.write_text(''.join(f'import BandWindow0PhysicalRow8Cell{j}\n' for j in range(34))+'''namespace RectangularH3.LowDeficit.BAND
theorem win0_C_read_row8_literals (f : Fin 34) :
    win0CRead 8 f = win0CArchived 8 f := by
  fin_cases f
'''+''.join(f'  · exact win0_C_read_row8_col{j}\n' for j in range(34))+'''#print axioms win0_C_read_row8_literals
end RectangularH3.LowDeficit.BAND
''')
