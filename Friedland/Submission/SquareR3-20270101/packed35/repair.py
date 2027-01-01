import re,sys,json,base64,gzip,hashlib
from pathlib import Path
p=Path(__file__).resolve().parent
d=json.loads((p/'files.json').read_text())
def repair(s):
 t='\n'.join((p/'bundle').read_text().splitlines()[10:240])+'\n'
 t=re.sub(r'(?m)^(?:#print|set_option).*\n','',t)
 t=re.sub(r'(?m)^(?=theorem |instance )','set_option maxRecDepth 9000 in\nset_option maxHeartbeats 6000000 in\n',t)
 s=re.sub(r'(?ms)^section\nnamespace Friedland.Binary\n.*?^end Friedland.Binary.Wide\nend\n','',s)
 assert 'namespace Friedland.Binary' not in s
 token='end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData\nend\n'
 idx=s.rindex(token)+len(token)
 s=s[:idx]+t+s[idx:]
 s=s.replace('/-!','/-').replace('/--','/-')
 s=re.sub(r'\bc\[(i(?:\.val)?)\]\?',r'(c)[\1]?',s)
 s=s.replace('set_option maxHeartbeats 0 in','set_option maxHeartbeats 4000000 in')
 if len(s.encode())>1894400:
  s=re.sub(r'(?m)^set_option maxRecDepth 50000 in\n(?=set_option maxHeartbeats 4000000 in\n(?:def|theorem) )','',s,count=750)
 return s
for k in sys.argv[1:] or list(d):
 path=Path(d[k]['path'])
 a=gzip.decompress(base64.b64decode((p/(k+'.b64')).read_bytes()))
 assert hashlib.sha256(a).hexdigest()==d[k]['sha']
 s=repair(a.decode())
 path.parent.mkdir(exist_ok=True)
 path.write_text(s)
 print(k,len(s.encode()),hashlib.sha256(s.encode()).hexdigest(),str(path))
