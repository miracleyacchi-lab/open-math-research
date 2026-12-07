import random
rng=random.Random(20261208)
def check(a,b,c):
    d=a+b+c-2;r=(a*b*c+d-1)//d;L=b+c-2;p=(a-3)//2;T=2*r//a;U=3*r//a;k=r-p*T-U
    assert 2<=T<=b and U>=b and 3*b-2*U>=2 and 0<=k<=p
    delta=p*max(0,2*(b*c-r)-L*T)+max(0,3*(b*c-r)-L*U)
    assert delta<=k*L
    if c==b:assert 3*b-2*U>=7
n=0
for a in range(9,202,2):
    for m in [a,a+1,4*(a-2),10*(a-2),a*a,2*a*a,10**9]+[rng.randrange(a,100*a*a) for _ in range(100)]:
        check(a,m,m);n+=1
print('square arithmetic controls',n)
n=0
for a in range(9,102,2):
    for b in range(a,201):
        for c in range(b,b+a-3):check(a,b,c);n+=1
    for b in (10**3,10**6,10**9):
        for c in range(b,b+a-3):check(a,b,c);n+=1
print('rectangle arithmetic controls',n)
