# Standalone exact rank certificate for all four double-star seeds.
P=1009
def rank(M):
    r=0
    for j in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][j]%P),None)
        if p is None:continue
        M[p],M[r]=M[r],M[p]
        u=pow(M[r][j],-1,P)
        M[r]=[a*u%P for a in M[r]]
        for i in range(r+1,len(M)):
            g=M[i][j]
            M[i]=[(a-g*b)%P for a,b in zip(M[i],M[r])]
        r+=1
    return r
def vector(i):return [pow(11,(4*i+k+6)**5+23*(4*i+k)**2,P) for k in range(4)]
def test(t,inside):
    q=1+t%2
    n=(t+2*inside)*q//2
    s=3*t-2
    x=list(map(vector,range(s+n+2)))
    M=[]
    def row(js,vs,u):
        v=[0]*(4*t*n)
        for j in js:
            for z,lamb in vs:
                for k in range(4):v[(j*t+z)*4+k]+=u[k]*lamb
        M.append(v)
    for j in range(n):
        for z in range(t):
            row([j],[(z,1)],x[z])
            row([j],[(z,1)],x[j+s])
        for i in range(2*t-2):row([j],[(0,1),(1+i//2,1+i%2)],x[i+t])
    for i in range(q):
        js=list(range(i*(1+inside),(i+1)*(1+inside)))
        if q==2:js.append(n-1)
        for z in range(t):row(js,[(z,1)],x[t+i] if inside else x[s+n+i])
        if inside:
            for k in range(4):row(js,[(0,1),(1,i+1)],[int(l==k) for l in range(4)])
    r=rank(M)
    print("t,inside,rows,cols,rank:",t,inside,len(M),len(M[0]),r)
    assert r==len(M[0])
if __name__=="__main__":
    for t in (2,3):
        for inside in (0,1):test(t,inside)
