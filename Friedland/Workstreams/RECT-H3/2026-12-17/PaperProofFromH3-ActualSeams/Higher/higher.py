"""Finite scalar comparison for generalized scalar reserve. Standard library."""
def reserve(a,b,E,k):
    B=b-k
    for t in range(0,a+k-1):
        h=(E-t+B-1)//B
        if h<2:continue
        p=max(k,h+(h-1)*max(0,k-h),t-k+1)
        T=B//h
        if p<a and T>=k and (a-p)*T>=(a-1)*k-t and p*k-k>=t:
            return h,p,t
    return None

def charged(a,b,E,c):
    L=a+b-2
    f=E-L
    D=c-L
    den=L*f*D
    C1=E*E*D
    C2=E*f*D+c*L*L
    C3=L*f*D+f*f*c+L*L*D
    C=max(C1,C2,C3)
    for k in range(max(3,(C1+den-1)//den),a+1):
        W=a+k-3
        if b<=2*k-2:break
        small=C
        if f>=L and (b-1)*(k+1)>=E:
            small=min(C,max(C1,(E+L)*f*D+L*L*f))
        if k*den<small:continue
        if E>2*(L-1):
            big=C
            if f>=L and f*D*L-L**3>=W*(f*f-L*L):
                big=C1
            if k*den*(b-2*k+2)<big*(b-k+1):continue
        trial=reserve(a,b,E,k)
        if trial:return (k,*trial)
    return None

def formats(b0,b1):
    for b in range(b0,b1):
        for a in range(9,b+1):
            L=a+b-2
            for E in range(2*b+1,3*b+1):
                f=E-L
                if f<=9 or L>=f*f-2*f:continue
                r=a*b-E
                lo=max(L+1,(r-1)*L//(E+1)+1)
                hi=min((a-1)*(b-1)-1,r*L//E)
                if lo<=hi:
                    yield a,b,E,lo,hi

if __name__=='__main__':
    from collections import Counter
    upper=[0]*4
    m=Counter(); triples=0
    for a,b,E,lo,hi in formats(65,350):
        y=charged(a,b,E,lo)
        if not y:raise ArithmeticError((a,b,E,lo,hi))
        for j in range(4):upper[j]=max(upper[j],y[j])
        m[y[1]]+=1
        triples+=hi-lo+1
    print("PASS intervals",sum(m.values()),"triples",triples,"by_h",sorted(m.items()),"max_k_p_t",[upper[i] for i in (0,2,3)])
