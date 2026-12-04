# Small integer replay for new boundary family
for d in range(4,10004):
    a=2*d*(d-1)+2; b=2*d; c=2*d*d+2; r=a*d+d
    h=a+b+c-2
    assert b<=a<=c<=(b-1)*(a-1)
    assert (r-1)*h<a*b*c<=r*h
    assert r*h-a*b*c==4*d*d-2*d
    assert 2*d<=c-2*d
    assert d*((a+d-1)//d)+d==min(d*(c-a),c)
    assert d*((a+d-1)//d)+d>min(d*(c-a),c-4)
print("PASS 10000 boundary family cases")
