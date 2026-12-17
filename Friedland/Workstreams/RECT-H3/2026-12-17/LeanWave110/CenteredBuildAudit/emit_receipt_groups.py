#!/usr/bin/env python3
"""Emit independent Nat receipt declarations for a raw module; do not run Lean."""
import argparse, hashlib, json, re
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('raw',type=Path,help='raw source defining a Nat -> Bool receipt')
    ap.add_argument('out',type=Path,help='new directory')
    ap.add_argument('--namespace',default='CenteredTightRaw')
    ap.add_argument('--name-prefix',default='CenteredTightCheckGroup')
    ap.add_argument('--suffix',default='145')
    ap.add_argument('--receivers',type=int,default=25)
    ap.add_argument('--group-size',type=int,default=5)
    a=ap.parse_args()
    if not isinstance(a.raw,Path) or a.raw.suffix!='.lean': raise SystemExit('raw must be a Lean source')
    raw=a.raw.read_bytes()
    flat='[A-Za-z_][A-Za-z_0-9]*'
    if not all(re.fullmatch(flat,x) for x in (a.raw.stem,a.name_prefix)):
        raise SystemExit('flat identifier required')
    if not re.fullmatch(r'[0-9]+',a.suffix) or not all(re.fullmatch(flat,n) for n in a.namespace.split('.')):
        raise SystemExit('invalid suffix or namespace')
    if not (1<=a.group_size<=a.receivers):raise SystemExit('empty receiver set or invalid partition')
    a.out.mkdir(parents=True,exist_ok=False)
    groups=[]
    for i,l in enumerate(range(0,a.receivers,a.group_size)):
        u=min(l+a.group_size,a.receivers)
        content=f'import {a.raw.stem}\n\nnamespace {a.namespace}\n'
        for g in range(l,u):
            content+=(f'set_option maxRecDepth 10000 in\nset_option maxHeartbeats 1000000 in\n'
                      f'theorem r{g} : receipt {g} = true := by decide +kernel\n')
        content+=f'#print axioms r{l}\nend {a.namespace}\n'
        name=f'{a.name_prefix}{i}{a.suffix}.lean'
        b=content.encode()
        (a.out/name).write_bytes(b)
        groups.append(dict(source=name,first=l,stopExclusive=u,sha256=sha(b)))
    print(json.dumps(dict(rawModule=a.raw.stem,rawSourceSha256=sha(raw),groups=groups,
                         evidence='source generation only; group size is a tuning parameter, not a theorem'),
                     indent=2))
if __name__=='__main__':main()
