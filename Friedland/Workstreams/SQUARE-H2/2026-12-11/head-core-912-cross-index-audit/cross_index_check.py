"""Reproduce the cross certificate in HeadCoreFactorPort.xeCode order.
Usage: python cross_index_check.py OddHeadCore912.lean [old_row_selections.json]
Only literal factors and row permutations are stored; no dense matrices.
"""
import json
import re
import sys
from pathlib import Path

P, A, Q, H = 1009, 9, 4, 4

def eliminate(matrix, order=None):
    n = len(matrix)
    ids = list(range(n)) if order is None else list(order)
    assert sorted(ids) == list(range(n))
    rows = [matrix[i][:] for i in ids]
    for k in range(n):
        if order is None:
            u = next(i for i in range(k, n) if rows[i][k])
            rows[k], rows[u] = rows[u], rows[k]
            ids[k], ids[u] = ids[u], ids[k]
        pivot = rows[k][k]
        if not pivot:
            return ids, k
        for i in range(k + 1, n):
            z = rows[i][k]
            if z:
                rows[i] = [(pivot*x-z*y) % P for x,y in zip(rows[i],rows[k])]
    assert all(rows[i][j] == 0 for i in range(n) for j in range(i))
    return ids, n

def check(pure, previous=None):
    width = A+2*(H+2)
    assert len(pure) == Q*A*width
    assert all(0 <= x < P for x in pure)
    def point(b,t):
        x = pure[(b*A+t)*width:(b*A+t+1)*width]
        return x[:A],x[A:A+2],x[A+H+2:A+H+4]
    def mat(b,c,interleaved):
        # xrCode: i*4+j*2+l. xeCode: t*4+side*2+d.
        labels = [(t,side,d) for t in range(A) for side in range(2) for d in range(2)]
        if not interleaved:
            labels.sort(key=lambda v:(v[1],v[0],v[2]))
        out = []
        for t,side,d in labels:
            x,y,z = point(b if side == 0 else c,t)
            out.append([(x[i]*y[j] if l==d else 0) % P if side==0 else
                        (x[i]*z[l] if j==d else 0) % P
                        for i in range(A) for j in range(2) for l in range(2)])
        return out
    result = []
    for b in range(Q):
        for c in range(Q):
            if b == c:
                continue
            M = mat(b,c,True)
            o,n = eliminate(M)
            assert n == 4*A and eliminate(M,o)[1] == n
            old,_ = eliminate(mat(b,c,False))
            if previous is not None:
                p = next(x for x in previous['crosses'] if x['head']==b and x['other']==c)
                assert old == p['row_order']
            # Relabel each old row index into the actual Lean row order.
            mapped = [(i%(2*A)//2)*4+(i//(2*A))*2+i%2 for i in old]
            assert eliminate(M,mapped)[1] == n
            result.append(dict(head=b,other=c,old_first_zero=eliminate(M,old)[1],row_order=o,translated_old=mapped))
    return result

if __name__ == '__main__':
    s = Path(sys.argv[1]).read_text()
    if sys.argv[1].endswith('.lean'):
        pure = [int(v) for v in re.findall(r'\d+',re.search(r'pure\s*:=\s*#\[([^\]]*)\]',s).group(1))]
    else:
        pure = [int(v) for v in re.findall(r'\d+',s.split('---')[1])]
    prev = json.loads(Path(sys.argv[2]).read_text()) if len(sys.argv)>2 else None
    print(json.dumps(check(pure,prev),separators=(',',':')))
