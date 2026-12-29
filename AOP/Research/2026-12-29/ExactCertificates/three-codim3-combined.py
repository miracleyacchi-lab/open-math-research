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

D3_CORES=[{"a":4,"b":5,"base":[[25,149,190,21,170,76,21],[15,136,72,25,62,20,44],[11,179,106,11,18,172,196],[5,95,198,2,169,30,93],[19,57,203,4,1,163,189],[22,95,40,20,16,19,6],[24,48,164,16,128,104,204],[20,193,17,18,22,64,30],[2,74,3,3,195,104,41],[6,150,42,22,75,197,62]],"single":[[[12,76,129,7,166,205,199],[17,13,117,17,20,8,61],[23,161,105,5,139,186,64],[4,147,128,13,16,13,187],[1,202,175,9,41,41,159],[9,155,82,15,60,163,48],[7,29,12,23,208,172,10],[8,65,118,19,30,105,95]],[[18,96,118,14,131,199,66],[13,114,140,26,157,155,110],[14,101,46,6,6,163,96],[16,176,188,10,104,92,89],[21,98,90,12,179,14,78],[10,60,132,8,94,62,102],[3,34,132,1,81,30,127],[26,61,169,24,51,141,89]]],"clusters":[{"t":0,"v":[[1,188,171,62,74,136,94],[2,54,190,62,180,98,128],[3,38,38,62,53,133,13],[4,106,30,62,30,47,185],[5,79,50,62,154,50,185],[6,49,147,62,121,44,104],[7,154,65,62,46,66,110],[8,116,150,62,86,93,32],[9,130,154,62,29,141,124]],"d":11},{"t":1,"v":[[10,11,134,1,89,115,202],[10,113,29,2,35,128,74],[10,38,109,3,139,144,194],[10,38,79,4,71,133,124],[10,73,60,5,91,183,30],[10,107,107,6,15,159,198],[10,40,128,7,151,121,29],[10,32,128,8,158,170,113],[10,188,119,9,83,28,59]],"d":53}]},{"a":3,"b":8,"base":[[20,170,10,179,65,159,112,8,43],[4,71,6,74,34,91,111,187,187],[1,132,8,126,8,204,57,41,133],[6,175,13,73,9,204,169,195,61],[14,10,4,194,28,20,157,116,61],[13,44,18,126,95,104,22,102,147],[9,63,14,2,136,148,183,84,130],[11,6,1,69,179,71,99,28,46],[2,58,16,158,170,110,156,18,72],[3,115,15,96,3,18,70,63,132],[5,41,20,5,64,53,130,157,66],[16,161,11,84,103,140,132,148,118]],"single":[[],[[8,202,9,79,63,170,136,38,96],[10,175,5,145,124,66,9,28,170],[17,185,12,64,14,54,153,112,44],[12,42,3,187,126,4,128,191,6],[15,98,2,24,182,69,168,112,126],[7,55,7,22,179,109,76,8,134],[18,159,17,85,206,147,181,184,32],[19,54,19,35,82,50,187,49,63]]],"clusters":[{"t":1,"v":[[202,63,1,203,114,85,188,22,43],[202,70,2,55,44,141,73,42,128],[202,28,3,86,27,101,140,199,181],[202,188,4,133,32,117,164,200,171],[202,42,5,111,150,21,124,26,39],[202,126,6,58,82,23,146,40,183],[202,131,7,181,155,20,160,30,137],[202,151,8,178,160,86,17,12,39],[202,54,9,40,113,95,23,177,161]],"d":79}]}]
D3_FINITE=[{"dims":[4,4,5],"pts":[[[4,21,14,9],[23,27,4,27],[1,7,12,4,14]],[[19,12,21,22],[1,12,21,14],[1,7,21,19,23]],[[25,22,14,10],[13,26,16,13],[13,26,15,10,11]],[[8,7,11,7],[11,5,11,22],[20,19,15,5,28]],[[18,18,19,14],[24,18,9,2],[17,3,12,24,21]],[[26,1,2,18],[14,8,24,1],[16,27,27,16,28]],[[17,14,6,7],[3,16,1,15],[14,10,23,18,14]],[[17,1,2,15],[8,17,11,17],[26,21,27,5,9]]],"routes":[{"r":7,"rank":77,"wanted":77},{"r":8,"rank":80,"wanted":80}]},{"dims":[3,6,6],"pts":[[[4,18,12],[9,25,27,9,14,6],[23,10,22,18,21,10]],[[4,23,9],[26,19,22,8,11,3],[20,18,19,27,18,28]],[[15,19,19],[8,6,4,4,10,13],[6,4,6,4,12,14]],[[20,14,23],[3,9,22,5,17,12],[1,2,21,4,8,4]],[[16,7,20],[14,3,8,10,25,8],[15,11,12,6,18,15]],[[27,15,14],[13,16,9,20,24,8],[12,8,1,20,16,3]],[[28,1,2],[20,9,28,22,22,2],[12,22,10,23,19,23]],[[5,6,28],[26,10,20,28,19,10],[4,11,7,27,21,4]],[[25,26,5],[16,18,17,19,7,16],[7,7,24,1,16,14]]],"routes":[{"r":8,"rank":104,"wanted":104},{"r":9,"rank":108,"wanted":108}]},{"dims":[3,6,7],"pts":[[[21,17,8],[3,20,23,23,2,16],[12,13,25,25,11,13,3]],[[3,28,14],[27,10,3,27,15,28],[6,13,5,12,23,12,6]],[[1,8,17],[12,23,16,12,21,21],[8,22,17,21,13,24,1]],[[19,14,1],[10,16,2,24,19,23],[11,20,3,26,3,24,1]],[[2,25,2],[25,7,21,19,9,28],[7,1,11,21,7,14,1]],[[16,1,22],[9,21,22,4,1,22],[6,7,3,7,10,26,27]],[[5,25,22],[5,8,23,20,6,24],[13,26,14,11,4,26,3]],[[27,12,2],[3,18,2,21,10,16],[13,27,25,1,23,7,19]],[[1,16,6],[23,18,6,4,5,5],[24,9,8,22,4,2,14]]],"routes":[{"r":9,"rank":126,"wanted":126},{"r":9,"rank":126,"wanted":126}]},{"dims":[3,7,8],"pts":[[[7,15,17],[16,12,17,15,13,24,20],[27,18,25,2,28,22,15,3]],[[17,13,16],[16,12,21,25,1,28,11],[6,10,19,20,4,5,14,10]],[[13,2,3],[12,1,2,12,14,26,27],[13,7,22,7,5,21,25,2]],[[1,28,20],[13,13,9,13,20,28,16],[2,3,2,3,5,25,13,23]],[[23,16,23],[2,13,1,20,25,9,25],[5,28,8,10,28,16,1,23]],[[17,17,18],[4,3,19,1,17,28,24],[23,13,28,16,22,25,26,19]],[[27,3,4],[19,24,5,2,21,10,19],[24,12,18,26,10,2,6,5]],[[28,6,5],[23,25,11,15,14,12,7],[19,16,13,13,6,14,6,5]],[[5,2,8],[23,12,13,4,26,23,6],[28,24,22,4,4,2,7,2]],[[5,10,8],[16,24,3,28,23,11,7],[25,16,15,12,5,7,18,26]],[[18,21,25],[10,25,25,6,24,15,6],[9,20,22,8,27,13,16,8]]],"routes":[{"r":10,"rank":160,"wanted":160},{"r":11,"rank":168,"wanted":168}]}]

def check_d3_core(core):
    a,b=core["a"],core["b"]; q0=a+b+1; w0=a*b
    assert w0==2*q0
    B=core["base"]; A,C=core["single"]
    for j in [0,a-1]:
        assert len({x[j] for x in B+A+C})==len(B)+len(A)+len(C)
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h=s+t; types=[0]*s+[1]*t; q=q0+h; w=w0+2*h
            us=[u+[0]*h for u in B]+[
                u+[int(i==j) for j in range(h)] for i,u in enumerate(A[:s]+C[:t])]
            data=[jet(u,a,b,types) for u in us]
            S=[f for f,d in data]
            assert len(rref(S,w)[1])==q
            normals=[ns(S+d,w) for f,d in data]
            assert all(len(z)==3 for z in normals)
            for g in [q//3,(q+2)//3]:
                assert len(rref([v for plane in normals[:g] for v in plane],w)[1])==min(q,3*g)
    fixed=[jet(u,a,b,[])[0] for u in B]
    for cl in core["clusters"]:
        t=cl["t"]; k=0 if t else a-1
        assert len({v[k] for v in cl["v"]})==1
        assert len({v[0 if t==0 else a-1] for v in cl["v"]})==9
        data=[jet(u,a,b,[]) for u in cl["v"]]
        normals=[ns(fixed+[f]+[z for j,z in enumerate(d) if j!=k],w0) for f,d in data]
        assert all(len(z)==3 for z in normals)
        rows=[[0 if j==i else sum(x*y for x,y in zip(v,f))*pow((j-i)%P,-1,P)%P
               for i,(f,d) in enumerate(data)]
              for j in range(3) for v in normals[j]]
        assert rref(rows,9)[2]==cl["d"]

def check_d3_finite(data):
    a,b,c=data["dims"]; N=a*b*c; D=a+b+c-2
    for ret in data["routes"]:
        r=ret["r"]; cols=[]
        for x,y,z in data["pts"][:r]:
            for h,n in enumerate([a,b,c]):
                for t in range(n):
                    cols.append([ (1 if h==0 else x[i])*(1 if h==1 else y[j])*(1 if h==2 else z[k])%P
                                  if (i,j,k)[h]==t else 0
                                  for i in range(a) for j in range(b) for k in range(c)])
        assert len(rref(list(zip(*cols)),len(cols))[1])==min(r*D,N)

for core in D3_CORES:
    check_d3_core(core)
for data in D3_FINITE:
    check_d3_finite(data)
print("90 codim3 residue cores, 3 pole blocks, 4 finite formats verified.")

P=251

def components(z):
    rows=[v for plane in z for v in plane]
    rel=ns(list(zip(*rows)),len(rows))
    return [[[sum(lam[3*i+k]*plane[k][j] for k in range(3)) % P
              for j in range(len(rows[0]))] for i,plane in enumerate(z)]
            for lam in rel]

def check_mixed_d3(core):
    a,b=core["a"],core["b"]; q0=a+b+1; w0=a*b
    B=core["base"]; A,C=core["single"]
    count=[0,0,0]
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h0=s+t; types=[0]*s+[1]*t; q=q0+h0; n=w0+2*h0
            h,w=divmod(q,3)
            if w==0:
                continue
            count[w]+=1
            us=[u+[0]*h0 for u in B] + [
                u+[int(i==j) for j in range(h0)] for i,u in enumerate(A[:s]+C[:t])]
            D=[jet(u,a,b,types) for u in us]
            S=[f for f,d in D]
            normals=[ns(S+d,n) for f,d in D]
            if w==1:
                groups=[normals[:h+1],normals[h+1:2*h+1],normals[2*h+1:]]
                L,B1,B2=groups
                rel=components(L)
                assert len(rel)==2
                for short in [B1,B2]:
                    rows=[v for plane in short for v in plane]
                    assert len(rref(rows,n)[1])==q-1
                    v=next(x for x in ns(rows,n) if len(rref(S+[x],n)[1])==q+1)
                    responses=[[sum(x*y for x,y in zip(z,v))%P for z in relation]
                               for relation in rel]
                    assert len(rref(responses,len(L))[1])==2
            else:
                groups=[normals[:h+1],normals[h+1:2*h+2],normals[2*h+2:]]
                L1,L2,short=groups
                rows=[v for plane in short for v in plane]
                assert len(rref(rows,n)[1])==q-2
                for long in [L1,L2]:
                    rel=components(long)
                    assert len(rel)==1
                    assert len(rref(rows+rel[0],n)[1])==q
    assert count==([0,27,27] if a==4 else [0,3,3])

    expected={(4,0):[11,114,143],(4,1):[53,234,169],(3,1):[79,23,27]}
    fixed=[jet(u,a,b,[])[0] for u in B]
    for cl in core["clusters"]:
        typ=cl["t"]; k=0 if typ else a-1
        D=[jet(u,a,b,[]) for u in cl["v"]]
        normals=[ns(fixed+[f]+[v for j,v in enumerate(d) if j!=k],w0) for f,d in D]
        dets=[]
        for first in [0,3,6]:
            rows=[[0 if i==j else sum(x*y for x,y in zip(z,f))*pow((j-i)%P,-1,P)%P
                   for i,(f,d) in enumerate(D)]
                  for j in range(first,first+3) for z in normals[j]]
            dets.append(rref(rows,9)[2])
        assert dets==expected[(a,typ)]

for core in D3_CORES:
    check_mixed_d3(core)
print("60 mixed residue configurations and 9 pole blocks verified.")
