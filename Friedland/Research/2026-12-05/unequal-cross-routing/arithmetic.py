from itertools import product
n=0
for f,g,ef,eg,em in product(range(13), repeat=5):
    if f<ef+em or g<eg+em:continue
    R=4;E=ef+eg+em
    if R<E:R=E
    D=2*R+f+g-E;P=max(R+f-ef-em,R+g-eg-em)
    v=min(abs(f-ef-z-(g-eg-em+z)) for z in range(em+1))
    assert (D-v)//2==min(D//2,D-P)
    for N in (0,1,min(D//2,D-P),D):
        df=max(0,R+f-N);dg=max(0,R+g-N)
        dim=max(0,D-2*N,P-N)
        assert dim==max(0,df+dg-E,df-ef-em,dg-eg-em)
        assert df+dg-dim==min(df+dg,E,dg+ef+em,df+eg+em)
    n+=1
print('imbalance and rank identities',n)
n=0
for m in range(4,81):
    for b in range(4*m+2,2*m*m-2*m,2):
        a=4*m+2;c=3*b-4*m;r=(2*m+1)*c//2;S=a+b-2
        assert a<=b<=c<=(a-1)*(b-1)
        assert r*(S+c)==a*b*c and c<=r<=a*b-S
        x=lambda z:(a-z)*(b-z)-(r-z)
        assert x(m)==m*m+m+b//2 and x(m+1)==m*m-m-b//2>0
        assert x(m)+x(m+1)==2*m*m
        n+=1
print('perfect family',n)
