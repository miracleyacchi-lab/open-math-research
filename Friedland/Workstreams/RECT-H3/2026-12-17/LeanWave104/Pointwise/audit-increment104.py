from pathlib import Path
import re
base=Path(__file__).resolve().parent
tsv=[tuple(map(int,line.split())) for line in (base/'masks.tsv').read_text().splitlines()]
def read(k):
    f=base/'checks'/f'ThirdPointwiseMaskChunk{k:03}.lean'
    r=[tuple(map(int,m)) for m in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',f.read_text())]
    assert r==tsv[32*k:32*(k+1)]
    return r
before=sum((read(k) for k in (*range(10),249)),[])
increment=sum((read(k) for k in range(10,18)),[])
def dims(xs): return {(a,b,a+b+1) for a,b,_ in xs}
x,y=dims(before),dims(increment)
assert len(x)==len(before)==347 and len(y)==len(increment)==256
assert not (x & y)
print(f'prior={len(x)} increment={len(y)} intersect={len(x&y)} total={len(x|y)}')
print(f'universe={len(tsv)} remaining={len(tsv)-len(x|y)}')
print(f'increment_key_range={min(y)}..{max(y)}')
