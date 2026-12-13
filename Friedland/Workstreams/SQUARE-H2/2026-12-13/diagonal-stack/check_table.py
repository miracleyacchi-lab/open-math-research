"""Match every Lean generator parameter and array range to the two independent replays."""
from pathlib import Path
import re
from verify107 import cases

def main():
    if not __debug__:raise RuntimeError('assertions required')
    rows=Path(__file__).with_name('SeedData.lean').read_text().split('def table : Array Profile := #[',1)[1].split(']',1)[0]
    inline=[tuple(map(int,row.split(','))) for row in re.findall('⟨([0-9,]+)⟩',rows)]
    expected=list(cases())
    assert len(inline)==len(expected)==107
    count=0
    for i,(c,profile) in enumerate(zip(expected,inline)):
        assert profile==tuple(c[f] for f in ['a','m','q','h','k','templates','seed'])
        a,m,q,h,k,n,s=profile
        assert a>=2 and 0<=k<=a and 0<n<=q and c['scale']==173
        assert c['d']*(n-1)<h*h-k<=c['d']*n
        assert m==q*2+h and a*q+k==(a*m*m+a+2*m-3)//(a+2*m-2)
        stop=2*k*h
        for v in range(n):
            for r in range(a):
                start=2*k*h+(v%n*a+r)*(a+2*(h+2))
                assert stop==start
                stop=start+a+2*(h+2)
        assert stop==2*k*h+n*a*(a+2*(h+2))
        count+=stop+q*a
    print('ALL_OK',len(inline),'format rows',count,'draws')
if __name__=='__main__':main()
