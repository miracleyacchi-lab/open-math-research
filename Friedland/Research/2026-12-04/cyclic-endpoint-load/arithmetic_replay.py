# Exact integer replay (no finite-field rank test).
def parameters(a,b,d):
    k=[a//b+(j<a%b) for j in range(b)]
    F=[sum((d-h)*k[(j+h)%b] for h in range(d)) for j in range(b)]
    f=[max(F)-F[(j+1)%b] for j in range(b)]
    S=[sum(k[(j+h)%b] for h in range(1,d+1)) for j in range(b)]
    assert all(S[j]+f[j]-f[j-1]==d*k[j] for j in range(b))
    assert max(f)<=d*(d+1)//2
    return k,f,S

count=0
for d in range(2,52):
    for Q in range(1,51):
        H=d*Q+1;b=d+H
        A0=max(b*d*(d+1)//2,2*b*H)
        T=max(A0,b,Q*(b-3)+1)
        for t in [T,T+1,T+123]:
            a=H*t+Q*Q-b+2;c=d*t+Q;r=a*d+Q
            assert a>=A0 and b<=c<=a<=(b-1)*(c-1)
            assert 0<Q<a and H*c-d*(a+b-2)==Q
            assert (r-1)*(a+b+c-2)<a*b*c<=r*(a+b+c-2)
            assert c>=d*d+d*((a+b-1)//b)
            count+=1
print('ARBITRARY REMAINDER FAMILY',count,'exact arithmetic instances')
