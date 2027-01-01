import re,zipfile
from pathlib import Path
z=zipfile.ZipFile('SquareH2-Recovered.zip')
o=Path('../split35/Invert.lean').read_text()
for k in ['Unit10_36_b0','Unit10_36_last','Unit9_41_b0','Unit10_37_b0']:
 s=z.read('proof/'+k+'.lean').decode()
 m=re.search(r'check (\d+) a x',s)[1]
 o+='\nnamespace '+k+'\n'+s[s.index('def expand'):s.index('theorem proof')]+'\n#eval (H2Numbers.inverseRows '+m+' a expand == x)\nend '+k+'\n'
Path('../split35/invtest.lean').write_text(o)
