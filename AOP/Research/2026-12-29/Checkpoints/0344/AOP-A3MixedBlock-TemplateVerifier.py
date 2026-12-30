# Python 3 deterministic exact finite-field verification of A3 mixed block templates.
# No packages beyond stdlib; integer arithmetic mod prime. Nonzero rank minor mod 1009 -> integer minor nonzero -> char 0.
P=1009
state=0
def reset(seed):
    global state
    state=seed
def rnd():
    global state
    state=(1664525*state+1013904223)&0xffffffff
    return 1+state%(P-1)
def vec(n): return [1]+[rnd() for _ in range(n-1)]
def e(n,i): return [int(j==i) for j in range(n)]
def tensor(a,b,c): return [x*y*z%P for x in a for y in b for z in c]
def rank(cols,N):
    R=0
    for j in range(N):
        if R==len(cols): break
        q=next((k for k in range(R,len(cols)) if cols[k][j]),None)
        if q is None: continue
        cols[R],cols[q]=cols[q],cols[R]
        inv=pow(cols[R][j],P-2,P)
        for t in range(j,N): cols[R][t]=cols[R][t]*inv%P
        for i in range(R+1,len(cols)):
            f=cols[i][j]
            if f:
                for t in range(j,N): cols[i][t]=(cols[i][t]-f*cols[R][t])%P
        R+=1
    return R
def run(A,B,C,g,hA,hB,hC,seed):
    reset(seed);cols=[]
    for _ in range(g):
        a,b,c=vec(A),vec(B),vec(C)
        cols.append(tensor(a,b,c))
        cols.extend(tensor(e(A,i),b,c) for i in range(1,A))
        cols.extend(tensor(a,e(B,i),c) for i in range(1,B))
        cols.extend(tensor(a,b,e(C,i)) for i in range(1,C))
    for _ in range(hA):
        b,c=vec(B),vec(C)
        cols.extend(tensor(e(A,i),b,c) for i in range(A))
    for _ in range(hB):
        a,c=vec(A),vec(C)
        cols.extend(tensor(a,e(B,i),c) for i in range(B))
    for _ in range(hC):
        a,b=vec(A),vec(B)
        cols.extend(tensor(a,b,e(C,i)) for i in range(C))
    n=len(cols);R=rank(cols,A*B*C)
    return n,R
def cases():
    seed=112233
    yield (3,3,3,3,2,0,0,seed); seed+=1
    yield (3,3,3,0,3,3,3,seed); seed+=1
    for t in (12,13,14):
        for u in range(-4,5):
            g=t+u;h=(3*t*t-g*(2*t+1))//3
            yield (3,t,t,g,h,0,0,seed);seed+=1
            yield (3,t,3,0,t-u,3,t+u,991123 if seed==112278 else seed);seed+=1
if __name__=='__main__':
    ncases=0
    for c in cases():
        n,R=run(*c)
        print(c,n,R,flush=True)
        assert n==R,c
        ncases+=1
    print('PASS',ncases)
