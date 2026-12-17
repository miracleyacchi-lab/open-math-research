from pathlib import Path
from runpy import run_path
chain=run_path(str(Path(__file__).with_name("a5-certs.py")))["chain"]
p=Path(__file__).parent
total=0
for row in (p/'live-a5.tsv').read_text().splitlines()[1:]:
    a,b,c,R,E=map(int,row.split())
    L=a+b-2
    f=E-L
    assert 0<f<L and R==(a*b*c+L+c-1)//(L+c) and E==a*b-R
    assert chain(a,b,c,1) is None
    print('chain',a,b,c,1,c*f,flush=True)
    total+=c*f
print('PASS',len((p/'live-a5.tsv').read_text().splitlines())-1,'total',total,flush=True)
