import json,re,sys
from pathlib import Path
from generate import data
for p in sorted(Path('.').glob('GF2Data[0-9]*.lean')):
 a,b,c=map(int,p.stem[7:].split('_'))
 expected = data(a,b,c,json.loads(p.with_name(f'wit-{a}-{b}-{c}.json').read_text()))
 matched=tuple(int(x,16) for x in re.findall(r'0x[0-9a-f]+',p.read_text()))
 assert matched==expected
 print('PASS',a,b,c,len(matched),'fields',flush=True)
