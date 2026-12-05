from random import Random
rng=Random(20261205)
for _ in range(20000):
    w=rng.randrange(2,1000);k=rng.randrange(w,100000)
    D=lambda n:n*(n-1)*(w-2)
    B=(w-1)*(w-2)+2*k*(w-2)
    assert D(k+w)-D(k)==w*B
    assert D(k+w)//w==D(k)//w+B
    assert (D(k+w)+w-1)//w==(D(k)+w-1)//w+B
    seedk=w+k%w;assert w<=seedk<2*w and (k-seedk)%w==0
print('PASS growth arithmetic 20000')
