"""Small-k constants only, not a search for tangent witnesses."""

def check(k,d,L):
    R=k//2+1
    h=max(0,(L+R-1)//R-d)
    P=(L-h)//d
    M=max(1,k//12)
    J=(2*d-1)*(2*d-2)//2
    B=d+(k-2*M+2)*(k-2*M+1)-2*J
    assert B>0
    q=max(2,(L+B-1)//B)
    z=(L+q-1)//q
    n=max((k*(L+2)+1)//2,(k+1)*L-4*k*k+1-d)
    m=max(R,q)
    N=n-h-2*m*k-1
    assert n-h >= (m-1)*(L+2-(m-1))
    assert m<=2*k
    assert N>=L+m
    assert k*L-4*k*k+2*k >= L+m
    assert d<=z<=B
    assert max(z,d+h)<=L-2*k
    assert n-h >= (P+1)*k+1
    assert 2*(R-2)>2*d-2
    if R-2 <= 2*d-2:
        g=2*d-2-(R-2)
        assert k-1+g*(g+1)//2<=J
    if 2*L>k*d:
        assert P>=q and (P-q)*M>=h+d-1
    else:
        assert d>=12 and k>=36 and q==2 and P>=17 and 16*M>=k
    assert P>=3

if __name__=="__main__":
    count=0
    for k in range(9,40):
        for d in range(3,k//3+1):
            for L in range(6*k-2,4*k*k+2*k+2*d+1):
                check(k,d,L)
                count+=1
    print("constant triples:",count)

