# Integer-only sufficient gates; compact transcription of the proved criterion.
# Full executed source and logs: friedland_partial_bridge_20261212.zip
def bridge_gate(b,T,q,p):
    u,v,L,R=2*b-q,2*T-p,q-b,p-T
    S=q*T+p*(b+1)-3*b*T
    if not (0<R and 0<u<=L and v>0 and p<=q and S>=0 and u*v>=L*R):
        return False
    d,z=divmod(L,u)
    H=d+bool(z)
    if not ((H+2)*u<=q and (H-1)*R<v):return False
    if z==0:return v>=d*R
    w=v-d*R
    return w>0 and (w>=R or (u//z)*w>=R)
def dense_gate(b,T,q,p):
    h=2*b-q
    if not(1<=h<=b and T<=p<=q):return False
    e,s=divmod(b,h);k=p-T
    return (k+2)*e>=T+1 and (h-s)*max(0,T-k*e)+s*max(0,T-k*(e+1))<=p
def h2_gate(b,c,r):
    h=2*b-r;T1,P1=b+1,b+h;T2,P2=c-b-1,b-2*h
    if not(1<=T2<=P2 and P1<=r):return False
    return all(dense_gate(b,T,r,P) or bridge_gate(b,T,r,P) for T,P in ((T1,P1),(T2,P2)))
