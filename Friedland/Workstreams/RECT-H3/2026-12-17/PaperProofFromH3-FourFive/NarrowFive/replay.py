import json
from pathlib import Path
from windows import cert
for a,b,c,seed,n,d in json.loads(Path("RANK-REQUESTS.json").read_text()):
 ok,x,y=cert(a,b,c,seed)
 assert ok and x==n and y==d,(a,b,c,seed,x,y)
 print(json.dumps([a,b,c,seed,x,y]),flush=True)
