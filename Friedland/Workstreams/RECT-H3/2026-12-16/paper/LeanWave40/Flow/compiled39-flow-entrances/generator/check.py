"""Exact base certificates for the two-seam positive-unit construction.

Python 3.10+; no external packages or randomized operations. Integer input
lifts; all divisions below are modulo Fermat prime 65537. This verifies the
finite hypotheses, not the seam extension proof, genericity, or Lean.
"""
import gzip,hashlib,json
from pathlib import Path

P=65537
def check(t):
    if not t: raise ArithmeticError("invalid certificate")
def digest(rows):
    return hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()

def dimension_one(rows):
    # Return rank, null vector and pivot columns; not a heuristic solver.
    a=[[z%P for z in row] for row in rows]
    n=len(a[0]);check(len(a)+1==n and all(len(r)==n for r in a))
    piv=[];kernel=[]
    for col in range(n):
        r=len(piv)
        nz=next((s for s in range(r,n-1) if a[s][col]),None)
        if nz is None:
            kernel.append(col);continue
        piv.append(col);a[r],a[nz]=a[nz],a[r]
        inv=pow(a[r][col],-1,P)
        a[r]=[v*inv%P for v in a[r]]
        for row in range(r+1,n-1):
            t=a[row][col]
            if t:
                a[row]=[(u-t*v)%P for u,v in zip(a[row],a[r])]
    check(len(piv)==n-1 and len(kernel)==1)
    y=[int(i==kernel[0]) for i in range(n)]
    for c,row in reversed(list(zip(piv,a))):
        y[c]=-sum(u*v for u,v in zip(row,y))%P
    check(any(y) and all(sum(u*v for u,v in zip(row,y))%P==0 for row in rows))
    return piv,y

def verify(data,save=False):
    q=data["q"];p=data["p"];e=data["E"];F=[tuple(f) for f in data["free"]]
    Z,V,X=data["Z"],data["V"],data["X"]
    j=len(p);t=len(e);a=2*j+t;s=a-2;n=2*j*s+2
    m=q//2;seam=(m//2,m+m//2)
    labels=[(l+b)%q for l in p for b in (0,1)]+e
    D=set(labels)-{0};C=set(range(q))-D
    check(p[:2]==[0,-1] and len(D)==s and len(set(e))==t)
    check(all(0<h<q for h in D) and labels.count(0)==2)
    check(len(F)==len(set(F))==n and all(u in e and k in C for u,k in F))
    check(t*q-a*s-2==t*len(C)-n>=0)
    for table,L in [(Z,q),(V,q),(X,t)]:
        check(len(table)==j and all(len(r)==L for r in table))
        check(all(1<=z<P for r in table for z in r))
    # The slope of phi_T(k) = k+T*band(k) in the two inserted lengths.
    def band(k):return sum(k>=b for b in seam)
    for h in [l+b for l in p for b in (0,1)]:
        check(band(h%q)==-2*(h//q))
    check(all(band(u)==1 for u in e))
    check(all(0<=u-l<q for u in e for l in p))
    check(min(p)==-1)
    for b in seam:
        check(b in C and 1<b and b+max(p)+2<q)
        check(all(W[b+d]==1 for W in V for d in range(-1,max(p)+2)))
    check(seam[1]-seam[0]>max(p)+2)
    for u,k in F:
        check(k not in seam)
        for l in p:
            # The case l=0 checks the argument u+k of V too.
            v=k+u-l
            check(v%q not in seam)
            check(band(v%q)==band(k)+1-2*(v//q))
    Eindex={u:i for i,u in enumerate(e)}
    # For variable F_{u,k} the weighted row is A. Arc is [k,k+u-l).
    A=[[X[i][Eindex[u]]*Z[i][k]*V[i][(u+k)%q]%P for u,k in F] for i in range(j)]
    def response(i,h,bit):
        return [(x*(int((h-k)%q < u-p[i])-int(bit==0 and k==h)))%P
                for x,(u,k) in zip(A[i],F)]
    rows=[]
    for i,l in enumerate(p):
        for label in e:
            rows.append([x*int(u==label) for x,(u,k) in zip(A[i],F)])
        for h in sorted(D):
            rows.append(response(i,h,1))
        for r in range(j):
            if r==i:continue
            for bit in (0,1):
                costs=[]
                for h in range(q):
                    z=(h+l+bit)%q
                    costs.append(Z[r][h]*V[r][z]*pow(Z[i][h]*V[i][z],-1,P)%P if h in C else 0)
                pre=[0]
                for z in costs+costs:pre.append(pre[-1]+z)
                row=[x*(pre[k+u-l]-pre[k]-int(bit==0)*costs[k])%P
                     for x,(u,k) in zip(A[i],F)]
                rows.append(row)
    rows.append(response(0,0,0))
    check(len(rows)==n-1)
    piv,y=dimension_one(rows)
    def run(i,h,b):return sum(x*z for x,z in zip(y,response(i,h,b)))%P
    obs=[run(0,h,0) for h in sorted(C) if h]
    obs+=[run(i,0,b) for i in range(j) for b in (0,1) if i or b]
    obs+=[y[F.index((h,0))] for h in e]
    check(len(obs)==q and all(obs))
    result={"rank":n-1,"matrix_sha256":digest(rows),"null":y,"pivots":piv,
            "response_sha256":digest(obs)}
    if save:data["audit"]=result
    else:check(result==data["audit"])
    print(f"a={a}, j={j}, q={q}: {n-1}x{n} rank {len(piv)}, "
          f"{len(obs)} nonzero responses, seams {seam}; {digest(rows)}")
    return a,j,q

if __name__=="__main__":
    check(all(P%d for d in range(2,257)))
    with gzip.open(Path(__file__).with_name("base.json.gz"),"rt") as handle:
        proofs=json.load(handle)
    check(len(proofs)==2*len(proofs[::2]))
    for left,right in zip(proofs[::2],proofs[1::2]):
        a,j,q=verify(left)
        check(verify(right)==(a,j,q+1))
        print(f"paired seeds ({a},{j}) supply base hypotheses for all lengths >= {q+2*j}")
