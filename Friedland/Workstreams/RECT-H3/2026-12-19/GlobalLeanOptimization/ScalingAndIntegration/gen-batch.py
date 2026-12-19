from pathlib import Path
here=Path(__file__).resolve().parent
for mode in ['Old','Fast','Compact']:
 stems=[f'B25_75_155{mode}00',f'B31_93_190{mode}00',f'B47_141_323{mode}00']
 imports=[]; bodies=[]
 for p in [here/f'{m}.lean' for m in stems]:
  lines=p.read_text().splitlines()
  for row in lines:
   if row.startswith('import ') and row not in imports: imports.append(row)
  bodies.extend([row for row in lines if not row.startswith('import ')] + [''])
 (here/f'CenteredBatch{mode}.lean').write_text('\n'.join(imports+['']+bodies))
