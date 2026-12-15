from math import isqrt
from collections import Counter

def arith(a,b,c):
    L=a+b-2;r=(a*b*c+L+c-1)//(L+c);h=r-c;E=a*b-r;d=E-L;S=r*L-c*E
    g,Y=divmod(E,L);K=r-g*c
    assert 1<=g and 2*g<a and K>=0 and S==K*L-Y*c
    k=1
    while k<a and k*(L-k)<r:k+=1
    old= h*(L-k)-S
    new= K*(L-k)-S
    return L,r,E,g,Y,K,S,k,old,new

def scan(A,B):
    cnt=Counter();examples=[];maxdims=[]
    for a in range(4,A+1):
      for b in range(a,B+1):
        for c in range(b+1,(a-1)*(b-1)):
            L,r,E,g,Y,K,S,k,old,new=arith(a,b,c)
            cnt['all']+=1
            if g>=2:cnt['g>=2']+=1
            if k>=a:continue
            if old>0 and new<=0:
                cnt['new_vs_single_hessian']+=1
                cnt[f'g={g}']+=1
                if Y:cnt['nonzero_Y']+=1
                if len(examples)<30 and Y:examples.append((a,b,c,g,Y,K,S,k,old,new))
                if Y and S>0 and g>=3 and len(maxdims)<10:maxdims.append((a,b,c,g,Y,K,S,k,old,new))
    print(cnt);print('examples',examples);print('higher_g',maxdims)
if __name__=='__main__':scan(25,50)


def extra(a,b,c,g,Y,L,K):
    s=0
    if Y>=L-g*(g+1):
      if g==1:
        q=min(Y//2,((a-1)//2)*((b-1)//2))
        if q:s=max(s,c*q//(q+1))
      else:
        q=min(Y//(g*(g+1)),(b-2*g)//(g+1))
        if q:s=max(s,min(c-2,c*q//(q+1)))
        if Y>=L-2*g and 2*g+1<=a:s=max(s,c//2)
    assert s*L<=c*Y, (a,b,c,g,Y,L,s)
    return min(s,K)

def scan2(A,B):
    cnt=Counter();examples=[];rankexamples=[]
    for a in range(4,A+1):
      for b in range(a,B+1):
        for c in range(b+1,(a-1)*(b-1)):
            L,r,E,g,Y,K,S,k,old,new=arith(a,b,c)
            s=extra(a,b,c,g,Y,L,K)
            kmax0=(c*(E-L)-1)//(r-c) if r>c else a-1
            kmax1=(c*Y-1)//K if K else -1
            kmax2=(c*Y-s*L-1)//(K-s) if K>s else -1
            cnt['all']+=1
            if s:cnt['mixed_applies']+=1
            if k>=a:continue
            oldcount=max(0,min(a-1,kmax0)-k+1);newcount=max(0,min(a-1,kmax1)-k+1);mixcount=max(0,min(a-1,kmax2)-k+1)
            cnt['old_k']+=oldcount;cnt['base_k']+=newcount;cnt['mix_k']+=mixcount
            if newcount>mixcount:
                cnt['mixed_excludes_k_forms']+=1
                if len(rankexamples)<10:rankexamples.append((a,b,c,g,Y,K,s,S,k,kmax1,kmax2))
            if oldcount and not mixcount and Y:
                cnt['nonzero_Y_full_vs_single']+=1
                cnt[f'g{g}']+=1
                if c*Y==s*L:cnt['direct_square']+=1
                else:cnt['hessian_needed']+=1
                if len(examples)<20:examples.append((a,b,c,g,Y,K,s,S,k,old,new,K-s))
    print(cnt);print('examples',examples);print('rankexamples',rankexamples)
if __name__=='__main__':scan2(25,50)
