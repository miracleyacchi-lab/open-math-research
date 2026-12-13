"""Exact check of the explicit two-plane construction. No search or randomness."""
import itertools
import json
from pathlib import Path


def marks(b,c,s):
    # A mark is (row support, column support, assigned cells).
    out=[]
    def add(rows,cols,cells):out.append((tuple(rows),tuple(cols),tuple(cells)))
    for i in range(s,b):
        for j in range(s,c):add([i],[j],[(i,j)])
    if s%2==0:
        for j in range(s,c):
            for i in range(0,s,2):add([i,i+1],[j],[(i,j),(i+1,j)])
        for i in range(s,b):
            for j in range(0,s,2):add([i],[j,j+1],[(i,j),(i,j+1)])
    else:
        # Cross strips: leave alternating head labels 0 and 1 unmatched.
        left=[]; right=[]
        for j in range(s,c):
            u=(j-s)%2
            rest=[i for i in range(s) if i!=u]
            for i,l in zip(rest[::2],rest[1::2]):add([i,l],[j],[(i,j),(l,j)])
            left.append((u,j))
        for i in range(s,b):
            u=1-(i-s)%2
            rest=[j for j in range(s) if j!=u]
            for j,l in zip(rest[::2],rest[1::2]):add([i],[j,l],[(i,j),(i,l)])
            right.append((i,u))
        for strip in (left,right):
            for (i,j),(l,n) in zip(strip[::2],strip[1::2]):add([i,l],[j,n],[(i,j),(l,n)])
        tail=[strip[-1] for strip in (left,right) if len(strip)%2]
        if tail:
            add([i for i,j in tail],[j for i,j in tail],tail)
    return out


def check(b,c,s):
    # After the s pure points: each head-tail cell has one unknown
    # with direction (-label,1); each tail-tail cell has two unknowns.
    residual={(i,j): (i if i<s else j if j<s else None)
              for i in range(b) for j in range(c) if i>=s or j>=s}
    out=marks(b,c,s)
    for rows,cols,cells in out:
        actual=set(itertools.product(rows,cols))&residual.keys()
        assert actual==set(cells),(b,c,s,rows,cols,cells,actual)
        labels=[residual.pop(cell) for cell in cells]
        if len(labels)==2:assert None not in labels and labels[0]!=labels[1]
        else:assert len(labels)==1
    assert not residual
    assert len(out)==b*c-(s*(b+c))//2
    return len(out)


def cover(a,b,c,r):
    if a%2:return None
    s=max(2,-(-2*(b*c-r)//(b+c-2)))
    if s<=min(b,c) and (a//2)*s<=r:return s
    return None


def main():
    tests=0; total=0
    for b in range(2,25):
        for c in range(2,25):
            for s in range(2,min(b,c)+1):
                total+=check(b,c,s);tests+=1
    for a in range(9,10000,2):
        m=((a-2)**2-1)//4;r=(a-2)*m//2
        assert m>=a and m%2==0 and r== -(-a*m*m//(a+2*m-2))
        assert cover(m,a,m,r)==a-2 and r%m!=0
    print(json.dumps({'local_profiles':tests,'marks_checked':total,'odd_family_profiles':4996}))
    # Optional pinned profile list from prior run (one record per anchor).
    import sys
    if len(sys.argv)>1:
        data=json.loads(Path(sys.argv[1]).read_text())
        passed=[]
        for row in data:
            a,m=row['a'],row['m'];r=-(-a*m*m//(a+2*m-2))
            for A,B,C in [(a,m,m),(m,a,m)]:
                s=cover(A,B,C,r)
                if s is not None:
                    check(B,C,s);passed.append([a,m,r,A,s]);break
        print(json.dumps({'anchors':len(data),'covered':passed},sort_keys=True))


if __name__=='__main__':main()
