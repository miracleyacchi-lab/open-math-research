from check import global_check
from collections import Counter
def construct(q,K,w):
    s=q*(w+1);x=s-w-1;A=2*s;B=K+w*(K-2);m=2*B-K;L=A+B-2;R=s*m+q;E=A*B-R
    C=(R-1)*L//(E+1)+1
    if not L<C<(A-1)*(B-1) or not (R-1)*(L+C)<A*B*C<=R*(L+C):return
    ell=C-(w+1)*m-1;N=x*m+q-1;D=K*ell-2*N
    r=max(2,2*((D+1)//2));d=r+2
    if not(r<=m-1 and d<=ell and (K*d-r)//2<=N):return
    return A,B,C,R,r,d,ell,N

if __name__=='__main__':
    co=Counter()
    for q in range(2,12):
     for K in range(4,100):
      for w in range(2,60):
       t=construct(q,K,w)
       if t:
        co['pass']+=1;co['K<16q^2 or w<K']+=(K<16*q*q or w<K)
    print('finite exact general-q relaxed gate',co,flush=True)
    for q,K,w in [(2,4,2),(2,5,2)]:
        A,B,C,R,r,d,ell,N=construct(q,K,w);s=A//2;m=R//s
        M=[m+int(h%(w+1)==w) for h in range(s)]
        F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        tags=[{(h-1)%s:1} for h in range(s)]
        loc=[(d,1,r,((2*B-M[g])*d-r)//2,0) for g in range(s)]
        plan=M,F,[ell]*s,[N]*s,[1]*s,tags,loc
        for j in range(20):
            chk=global_check(A,B,C,F,r,46200+j,False,plan)
            if chk:break
        assert chk
        print('PASS exact general-q full-edge all target normalized',A,B,C,chk[:3],'retry',j,flush=True)
