# Integer-only sufficient bounds (compact transcription).
def balanced(n,k):
    d,r=divmod(n,k)
    return [(k-r,d),(r,d+1)]
def cauchy_defect(A,G,D,B):
    if min(A,G,D,B)==0:return G*B
    if A<=G or D>=B:return G*B-min(A,G)*min(D,B)
    return sum(x*y*max(0,t-s) for x,s in balanced(A-G,G) for y,t in balanced(B-D,D))
def degree_defect(A,G,D,B,m):
    if min(A,G,D,B)==0:return G*B
    if A<=G or D>=B:return G*B-min(A,G)*min(D,B)
    if G<=m:return max(0,G*B-A*D)
    F=[0]+[10**100]*G
    for g in range(1,G+1):
        F[g]=min(F[g-z]+(z*B+D-1)//D for z in range(1,min(m,g)+1))
    return min(cauchy_defect(A,G,D,B),D*max(0,F[G]-A))
def gate(b,T,q,p):
    u,L,v,R=2*b-q,q-b,2*T-p,p-T
    S=q*T+p*(b+1)-3*b*T
    if not(0<u<L and 0<R<v and T<=p<=q and S>=0):return False
    K,J=L-u,v-R
    d,A=divmod(u,K);e,B=divmod(R,J);G,D=K-A,J-B
    if d!=e or not min(A,B,G,D):return False
    return degree_defect(min(A,q-p),G,D,B,3*d+4)<=S
