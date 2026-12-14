"""Fetch the exact public inputs used by the two separate H2 checks."""
import argparse,hashlib,json,re,urllib.request,time
from pathlib import Path
HERE=Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('dest',type=Path)
    p.add_argument('--checkout',type=Path)
    args=p.parse_args()
    m=json.loads((HERE/'evidence/manifest.json').read_bytes())
    rev=m['upstream']
    if not re.fullmatch('[0-9a-f]{40}',rev):raise ValueError(rev)
    for n,oid in m['official_inputs'].items():
        if n.startswith('/') or '..' in Path(n).parts:raise ValueError(n)
        dest=args.dest/n
        if args.checkout:data=(args.checkout/n).read_bytes()
        elif dest.exists():data=dest.read_bytes()
        else:
            url='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+rev+'/'+n
            for trial in range(4):
                try:
                    with urllib.request.urlopen(url,timeout=45) as r:data=r.read()
                    break
                except OSError:
                    if trial==3:raise
                    time.sleep(2**trial)
        if hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()!=oid:raise ValueError(n)
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists():dest.write_bytes(data)
        elif dest.read_bytes()!=data:raise ValueError(dest)
    print('Pinned upstream inputs:',len(m['official_inputs']),rev)

if __name__=='__main__':main()
