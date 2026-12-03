from math import gcd

def family(a,b,m,k):
    p=(k+1)*m+k;s=a+b-2
    if a<2*m+2 or b<a or (a*b)%p or s%(k+1):return None
    u=s//(k+1);L=a*b//p-u;r=p*L;c=(k+1)*L
    if L<2 or u<m*(m+1) or not b<=c<=(a-1)*(b-1):return None
    M=2*m+k*(m+1) if m>=2 else m+k*(m+1)
    C=b-M;e=u-m*(m+1);P=min(a-m-1,(a-m)//2)
    if M>min(b,r) or k*e>min(r-M,P*C) or e>C:return None
    assert r*(s+c)==a*b*c and a*b-r==p*u and gcd(p,k+1)==1
    assert (a-m)*(b-m)-(r-m)==k*u+m*(m-1)
    assert (a-m-1)*(b-m-1)-(r-m-1)==-e
    return c,r,p,M,k*e,C

count=obstruction=shared=0
examples=[]
for a in range(4,31):
    for b in range(a,301):
        for m in range(1,(a-2)//2+1):
            for k in range(1,min(b//(m+1),60)+1):
                v=family(a,b,m,k)
                if v:
                    c,r,p,M,ell,C=v;count+=1;obstruction+=p>a;shared+=ell>C
                    if p>a and ell>C and len(examples)<6:examples.append((a,b,c,r,m,k,p,M,ell,C))
print('PERFECT_FAMILY_SCREEN',dict(a_range=(4,30),b_max=300,k_max=60,forms=count,numerator_gt_a=obstruction,requires_shared_channels_for_this_witness=shared),flush=True)
print('SHARED_CHANNEL_EXAMPLES',examples,flush=True)
for t in range(1,10002):
    v=family(7,11+44*t,2,3)
    assert v and v[:3]==(12+68*t,33+187*t,11)
print('OBSTRUCTION_FAMILY_ARITHMETIC',10001,flush=True)
