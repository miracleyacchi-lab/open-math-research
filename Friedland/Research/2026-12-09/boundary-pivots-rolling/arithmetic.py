"""Exact arithmetic controls for the rolling square family, not its proof."""
n=0
for w in range(3,20002,2):
    t=4*w*w+4;a=t+1;G=2*w*w-w+2;g=2*w*w+w+2
    p=(G+2)*g;m=2*p;k=2*g;r=t*p+k;d=8*w*w+4*w+12
    L=a+m-2;D=L+m;sig=r*D-a*m*m
    assert a<=m<=(a-1)*(m-1) and 0<k<p and d==2*a*m-t*L-2*r
    assert sig==(4*w-10)*g and 0<=sig<D
    s0=d//2;b0=m-G*s0;h=2*w;E=a-t//2;r0=a*b0-(t*(a+b0-2)+d)//2
    assert b0==t+6*w and a+b0-2-d==2*w-5
    assert d<=(t-2)*(b0+a-2*t) and 1<=h<=min(b0-t,t-2)
    assert r0>=3*t+2+h and s0*E>=t and 2<=t//2 and 3<=E
    assert 2*((s0+h-1)//h)<=b0-t-1
    assert r0+G*s0*E==r
    # The previous displayed singleton-seed joint-axis criterion.
    nold=1+(m-t-2)//d
    assert 2*nold==G+1 and k*nold<p
    # The previous one-shot two-receiver singleton-base model needs all G own sets.
    assert r0<(G+2)*t+2
    # The fixed two-pivot boundary sufficient bound at the maximum base for this growth.
    assert d>2*b0-t-4
    n+=1
print('rolling family arithmetic',n,'PASS')
