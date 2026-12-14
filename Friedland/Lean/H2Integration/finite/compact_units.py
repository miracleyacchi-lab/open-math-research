"""Generate 10-bit right inverse witnesses for a selected archived format.
No digit expansion rule is trusted. Lean checks the actual expanded values.
"""
from pathlib import Path
from emit_rows import HERE,decode,units,vector,sha
import argparse,json

def masks(n):
    for i in reversed(range((n-1).bit_length())):
        s=1<<i
        yield 29*s,sum(((1<<(10*min(s,n-k)))-1)<<(39*k) for k in range(0,n,s))

def render(name,A,X):
    n=len(A)
    ms=list(masks(n))
    for x in X.astype(int).tolist():
        a=sum(v<<(10*j) for j,v in enumerate(x))
        for shift,mask in ms:a=(a|(a<<shift))&mask
        assert a==sum(v<<(39*j) for j,v in enumerate(x))
    steps=''.join(f'  let y := (y ||| (y <<< {s})) &&& {hex(m)}\n' for s,m in ms)
    return (f'import NumericRows\nnamespace Friedland.Word.Numeric.{name}\n'
            'set_option maxRecDepth 28000\nset_option maxHeartbeats 20000000\n'
            f'def expand (y:Nat) : Nat :=\n{steps}  y\n'
            f'def a : Array Nat := {vector(A,10)}\n'
            f'def x : Array Nat := ({vector(X,10)} : Array Nat).map expand\n'
            f'theorem proof : check {n} a x = true := by decide +kernel\n'
            f'#print axioms proof\nend Friedland.Word.Numeric.{name}\n')

def main():
    if not __debug__:raise ValueError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('keys',nargs='+')
    args=p.parse_args()
    data,cores,prior=(json.loads(f.read_bytes()) for f in (HERE/'templates61.json',HERE/'core61.json',
                     HERE.parent/'records/integration/inverses61.json'))
    assert prior['certificate_file']==sha((HERE/'templates61.json').read_bytes())
    args.out.mkdir(exist_ok=True,parents=True)
    for key in args.keys:
        for part,A,X in units(decode(data[key]),decode(cores[key]),prior['results'][key],{'core','border'}):
            name='Unit'+key+'_'+part
            raw=render(name,A,X).encode()
            (args.out/(name+'.lean')).write_bytes(raw)
            print(name,len(A),len(raw),sha(raw))
if __name__=='__main__':main()
