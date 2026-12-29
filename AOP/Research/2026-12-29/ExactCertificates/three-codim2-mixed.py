P=251
CORES=[{"a":4,"b":4,"base":[[91,24,50,4,109,108],[3,94,56,34,35,117],[102,33,37,108,1,38],[116,105,63,115,32,43],[49,7,46,38,98,105],[30,98,70,110,74,17],[26,54,58,83,90,4],[110,54,113,35,68,56]],"single":[[[117,63,69,69,125,39],[70,7,69,89,51,17],[81,69,16,95,64,71]],[[36,25,37,57,49,21],[95,60,88,49,109,100],[22,73,119,20,21,69]]],"clusters":[{"t":0,"v":[[27,73,51,99,63,125],[66,111,46,99,91,42],[79,93,33,99,97,15],[52,3,92,99,85,73]],"d":209},{"t":1,"v":[[29,30,8,108,22,100],[29,86,118,71,13,43],[29,102,72,24,83,106],[29,19,75,54,38,85]],"d":72}]},{"a":3,"b":6,"base":[[2,57,64,15,16,59,48],[67,42,45,28,21,42,63],[60,63,70,37,30,45,32],[47,66,9,24,59,4,67],[12,55,60,19,28,17,12],[31,50,23,44,43,44,41],[4,63,8,11,20,19,22],[53,2,15,56,23,40,9],[34,39,58,11,32,1,66]],"single":[[],[[65,54,35,44,31,64,43],[6,17,30,45,44,11,48],[39,50,55,30,1,36,57]]],"clusters":[{"t":1,"v":[[54,29,60,25,58,29,10],[54,8,23,10,35,2,7],[54,61,10,3,14,47,68],[54,46,15,18,25,48,61]],"d":94}]}]
CASE356=[[[8,21,16],[14,8,2,3,5],[7,2,22,15,9,25]],[[23,3,15],[19,15,12,21,19],[14,16,20,5,18,13]],[[22,1,14],[22,16,15,8,3],[24,8,8,9,4,10]],[[11,14,22],[10,25,9,11,22],[24,2,13,7,12,16]],[[20,4,17],[21,8,5,19,5],[7,19,1,16,16,22]],[[3,12,4],[14,6,15,11,21],[11,14,18,25,24,1]],[[21,24,19],[25,17,9,20,17],[23,15,20,24,8,18]],[[23,24,19],[15,11,20,2,5],[1,7,13,21,12,22]]]

def rref(rows,n):
    E=[[v % P for v in row] for row in rows]
    piv=[]; determinant=1; r=0
    for c in range(n):
        i=next((i for i in range(r,len(E)) if E[i][c]),None)
        if i is None:
            continue
        if i!=r:
            E[i],E[r]=E[r],E[i]
            determinant=-determinant
        a=E[r][c]
        determinant=determinant*a%P
        inv=pow(a,-1,P)
        for j in range(c,n):
            E[r][j]=E[r][j]*inv%P
        for k in range(len(E)):
            if k!=r and E[k][c]:
                t=E[k][c]
                for j in range(c,n):
                    E[k][j]=(E[k][j]-t*E[r][j])%P
        piv.append(c); r+=1
    return E,piv,determinant if len(piv)==n else 0

def ns(rows,n):
    E,piv,_=rref(rows,n)
    out=[]
    for c in range(n):
        if c in piv:
            continue
        v=[0]*n
        v[c]=1
        for i,j in enumerate(piv):
            v[j]=(-E[i][c])%P
        out.append(v)
    return out

def jet(u,a,b,types):
    ell=a+b-2
    A=[1]+u[:a-1]; B=[1]+u[a-1:ell]
    f=[x*y%P for x in A for y in B]
    d=[[ (B[j] if i==k+1 else 0) if k<a-1 else
         (A[i] if k<ell and j==k-a+2 else 0)
         for i in range(a) for j in range(b)] for k in range(len(u))]
    for e,t in enumerate(types):
        k=(a-1) if t==0 else 0
        x,s=u[ell+e],u[k]
        f.extend([x,x*s%P])
        for j,row in enumerate(d):
            row.extend([int(j==ell+e),s if j==ell+e else (x if j==k else 0)])
    return f,d

def verify(core):
    a,b=core["a"],core["b"]; ell=a+b-2; q0=ell+2; w0=a*b
    B=core["base"]; A,C=core["single"]
    for k in [0,a-1]:
        assert len({x[k] for x in B+A+C})==len(B)+len(A)+len(C)
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h=s+t; types=[0]*s+[1]*t; q=q0+h; w=w0+2*h; g=(q+1)//2
            us=[x+[0]*h for x in B]
            us += [x+[int(i==j) for j in range(h)] for i,x in enumerate(A[:s]+C[:t])]
            D=[jet(u,a,b,types) for u in us]
            S=[f for f,_ in D]
            assert len(rref(S,w)[1])==q
            normals=[ns(S+d,w) for _,d in D]
            assert all(len(z)==2 for z in normals)
            assert len(rref([v for z in normals[:g] for v in z],w)[1])==q
            assert len(rref([v for z in normals[:q//2] for v in z],w)[1])==2*(q//2)
    base=[jet(u,a,b,[])[0] for u in B]
    for c in core["clusters"]:
        typ,pts,det=c["t"],c["v"],c["d"]
        k=(a-1) if typ==0 else 0
        assert len({x[k] for x in pts})==1
        assert len({x[0 if typ==0 else a-1] for x in pts})==4
        data=[jet(x,a,b,[]) for x in pts]
        normals=[ns(base+[f]+[v for j,v in enumerate(d) if j!=k],w0) for f,d in data]
        assert all(len(v)==2 for v in normals)
        rows=[[0 if i==j else sum(a*b for a,b in zip(z,f))*pow((j-i)%P,-1,P)%P
               for i,(f,_) in enumerate(data)] for j in range(2) for z in normals[j]]
        assert rref(rows,4)[2]==det

def verify_356(r):
    C=[]
    for a,b,c in CASE356[:r]:
        for d,n in enumerate([3,5,6]):
            for e in range(n):
                C.append([(((1 if d==0 else a[i])*(1 if d==1 else b[j])*
                            (1 if d==2 else c[k])) % P) if [i,j,k][d]==e else 0
                          for i in range(3) for j in range(5) for k in range(6)])
    return len(rref(list(zip(*C)),len(C))[1])

for core in CORES:
    verify(core)
assert [verify_356(r) for r in [7,8]] == [84,90]
print("20 residue cores, 3 pole determinants, and the (3,5,6) two ranks verified.")

def check_mixed(core):
    a,b=core["a"],core["b"]; w0=a*b; q0=w0//2
    B=core["base"]; A,C=core["single"]
    count=0
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h=s+t; types=[0]*s+[1]*t; q=q0+h; w=w0+2*h
            if q % 2 == 0:
                continue
            g=(q+1)//2
            us=[u+[0]*h for u in B] + [
                u+[int(i==j) for j in range(h)] for i,u in enumerate(A[:s]+C[:t])]
            data=[jet(u,a,b,types) for u in us]
            S=[f for f,d in data]
            normals=[ns(S+d,w) for f,d in data]
            long=[v for z in normals[:g] for v in z]
            short=[v for z in normals[g:] for v in z]
            assert len(rref(long,w)[1])==q
            assert len(rref(short,w)[1])==q-1
            relation=ns(list(zip(*long)),len(long))
            assert len(relation)==1
            lam=relation[0]
            owner0=[(lam[0]*x+lam[1]*y)%P for x,y in zip(long[0],long[1])]
            assert len(rref(short+[owner0],w)[1])==q
            count+=1
    assert count==(8 if a==4 else 2)

    fixed=[jet(u,a,b,[])[0] for u in B]
    second = { (4,0):18, (4,1):97, (3,1):178 }
    for tail in core["clusters"]:
        typ=tail["t"]; k=0 if typ else a-1
        D=[jet(u,a,b,[]) for u in tail["v"]]
        normals=[ns(fixed+[f]+[v for j,v in enumerate(d) if j!=k],w0) for f,d in D]
        for first,expected in [(0,tail["d"]),(2,second[(a,typ)])]:
            rows=[[0 if i==j else sum(x*y for x,y in zip(z,f))*pow((j-i)%P,-1,P)%P
                   for i,(f,d) in enumerate(D)]
                  for j in range(first,first+2) for z in normals[j]]
            assert rref(rows,4)[2]==expected

for core in CORES:
    check_mixed(core)
print("Ten mixed residue cores and six half-pole blocks verified.")

