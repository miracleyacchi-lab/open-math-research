from pathlib import Path
import re,sys
b=Path('h3-publish-1552/G29')
c=int(sys.argv[1]); prior=sys.argv[2]
assert len(prior)==64
s=Path('h3-publish-1248/G29/seal616.py').read_text()
m={'552':str(c-32),'584':str(c),'616':str(c+32),'4104a5d7a241727e3f3828cf2ddfcc0c0bc8e51cd1be4b7dac4619fb4dbfede8':prior}
s=re.sub('|'.join(m),lambda h:m[h[0]],s)
p=b/f'seal{c+32}.py'
if p.exists(): assert p.read_text()==s
else: p.write_text(s)
