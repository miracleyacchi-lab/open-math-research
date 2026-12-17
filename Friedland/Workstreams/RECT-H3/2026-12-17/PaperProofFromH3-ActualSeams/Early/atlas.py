from fractions import Fraction
from math import ceil
import json
import sys
def seeds(a, gap, parity):
    D=a-2-gap; J=a+gap-2
    b0=a+(parity-a)%2
    lim=(a*D-1)//2
    oth=(a*parity)%2
    out={b0}
    for s in range(oth,lim+1,2):
        b=max(b0,ceil(Fraction(s*J,a*D-2*s)))
        b+=(parity-b)%2
        out.add(b)
    return sorted(out)
def atlas(lo,hi,filter3=True):
    out=set()
    for a in range(lo,hi+1):
        for gap in range(1,a-2):
            for parity in (0,1):
                for b in seeds(a,gap,parity):
                    if filter3 and b<=3*a:continue
                    c=b+gap
                    out.add((a,b,c,ceil(Fraction(a*b*c,a+b+c-2))))
    return sorted(out)
if __name__=='__main__':
    print(json.dumps(atlas(int(sys.argv[1]),int(sys.argv[2]))))
