"""Independent finite accounting, not a substitute for Lean.
Runs on Python 3 without network, third-party packages or seed files."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys
def rank(a,b,c): return (a*b*c+a+b+c-3)//(a+b+c-2)
def wide(a,b,c,r):
    q=min(a,r//(c//2))
    return c%2==0 and q>=3 and 2*a*b<=2*r+q*(a+b-2)
def simple(a,b,c,r):
    return (b*c<=r+(r//a)*(b+c-2) or a*c<=r+(r//b)*(a+c-2)
            or a*b<=r+min(a//2,b//2,r//c)*(a+b-2) or wide(a,b,c,r))
def paid(a,b,c,r):
    if a<3 or c>=r or r>(a-1)*b: return False
    def price(u):
        h=r-c+(a-1)*u
        return (u*(c+u)+h-1)//h
    q,s=divmod((a-1)*b-r,a-2)
    return price(a-2)*q+price(s)<=b
def orient(a,b,c,r):
    return 1*paid(a,b,c,r)+2*paid(b,a,c,r)
def verify():
    endpoints=Counter(); projects=Counter(); extra=Counter()
    records=[]
    for a in range(13,25):
        for b in range(a,65):
            L=a+b-2; limit=(a-1)*(b-1)-1
            for d in range(L+3,3*b+1):
                R=a*b-d; t=min(limit,R*L//d)
                if not b<t or t+5<2*L or rank(a,b,t)!=R: continue
                if simple(a,b,t,R) or wide(a,t,b,R) or wide(b,t,a,R): continue
                lo=max(2*L-5,(R-1)*L//(d+1)+1)
                assert b<lo<=t<=limit and rank(a,b,lo)==R
                assert t==limit or rank(a,b,t+1)>R
                x=orient(a,b,t,R)
                endpoints[x]+=1; projects[x]+=t-lo+1
                if x==2:
                    assert a%2==0 and d==a+2*(b-2)
                hit=[]
                for c in range(lo,t+1):
                    assert rank(a,b,c)==R
                    y=orient(a,b,c,R)
                    assert (x&y)==x
                    if x==0:extra[y]+=1
                    if y:hit.append((c,y))
                if hit:
                    records.append((a,b,d,R,lo,t,x,hit[-1][0],len(hit)))
                    assert hit[-1][0]==lo+len(hit)-1
    for label,table in [('endpoint',endpoints),('predecessor_including_endpoint',projects),
                        ('when_endpoint_not_paid',extra)]:
        print(label,'none',table[0],'forward_only',table[1],'reverse_only',table[2],
              'both',table[3],'total',sum(table.values()))
    print('endpoint_hits',sum(endpoints.values())-endpoints[0])
    print('covered_by_paid_endpoints',sum(projects.values())-projects[0])
    print('additional_inside_only',sum(extra.values())-extra[0])
    print('all_direct_hits',sum(projects.values())-extra[0])
    print('unpaid_triples',extra[0])
    assert sum(endpoints.values())==32143 and sum(projects.values())==186431
    rows='a,b,d,R,lo,top,endpoint_orientation,last_direct_hit,direct_count\n'
    rows+=''.join(','.join(map(str,row))+'\n' for row in records)
    print('hit_intervals',len(records),'sha256',sha256(rows.encode()).hexdigest())
    if len(sys.argv)>1: Path(sys.argv[1]).write_bytes(rows.encode())
if __name__=='__main__': verify()
