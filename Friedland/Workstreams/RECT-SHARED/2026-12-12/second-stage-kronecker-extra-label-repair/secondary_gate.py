def secondary_gate(b,T,q,p,rank):
    u,L,v,R=2*b-q,q-b,2*T-p,p-T
    S=q*T+p*(b+1)-3*b*T
    if not (0<u<L and 0<R<v and p<=q and S>=0):return False
    K,J=L-u,v-R;d,A=divmod(u,K);e,B=divmod(R,J);G,D=K-A,J-B
    if not (d==e==0 and 0<G<A<=2*G and 0<D<B):return False
    a,c=A-G,B-D;t,x=divmod(G,a);s,z=divmod(D,c)
    y,w=a-x,c-z
    if t!=s or not min(x,y,z,w) or y>min(q-p,2*G-A):return False
    return x*w-rank(t+1,y,x,w,z)<=S
