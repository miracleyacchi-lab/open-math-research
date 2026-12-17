import json
from pathlib import Path
path=Path(__file__).resolve().parents[1]/"packets31.json"
print("a,b,c i f M_i,K_f,d_i,e_f,N_f,K_fe_f charge slack")
for a,b,c,packets in json.loads(path.read_text()):
    L=a+b-2;R=(a*b*c+L+c-1)//(L+c)
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    costs=[0]*a
    for i,m,j,q,targets in packets:
        d=M[i]+M[(i+1)%a]-b
        if j==-1: costs[i]+=2
        elif j>d: costs[i]+=m*(j-d)
    for i,C in enumerate(costs):
        if C:
            f=(i+1)%a
            K=b-M[f];d=M[i]-K;e=c-M[f]-M[i];N=R-M[f]-M[i]
            assert 0<C<=N-K*e
            print((a,b,c),i,f,(M[i],K,d,e,N,K*e),C,N-K*e-C)
