"""Split only the failed second W half, retain accepted P0."""
from pathlib import Path
import sys
p=Path(sys.argv[1]); stem='6W41312'
f=p/f'BandCWGrid{stem}P1.lean'; s=f.read_text()
for label,w,o in [('Lo',8,17),('Hi',9,25)]:
    (p/f'BandCWGrid{stem}P1{label}.lean').write_text(s.replace('P1',f'P1{label}').replace('Fin 17',f'Fin {w}').replace('17+i.val',f'{o}+i.val'))
f=p/f'BandCWActual{stem}.lean';s=f.read_text().replace(f'import BandCWGrid{stem}P1\n',f'import BandCWGrid{stem}P1Lo\nimport BandCWGrid{stem}P1Hi\n')
a=s.index('  · let k : Fin 17'); b=s.index('\nprivate theorem hcheck',a)
s=s[:a]+f'''  · by_cases h2 : i.val < 25
    · let k : Fin 8 := ⟨i.val-17,by omega⟩
      have he : (⟨17+k.val,by omega⟩ : Fin 34) = i := Fin.ext (by change 17+(i.val-17)=i.val; omega)
      simpa only [he] using cwW_physical{stem}P1Lo k j
    · let k : Fin 9 := ⟨i.val-25,by omega⟩
      have he : (⟨25+k.val,by omega⟩ : Fin 34) = i := Fin.ext (by change 25+(i.val-25)=i.val; omega)
      simpa only [he] using cwW_physical{stem}P1Hi k j
'''+s[b:]
(p/f'BandCWActualSplit{stem}.lean').write_text(s)
