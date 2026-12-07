from verify import setup, reduced, dense, check_cuts
A,B,C,r=5,3,5,7
ms=[3,2,2]
U=[set() for _ in ms]
P=[set(range(B))-{g} for g in range(B)]
assert check_cuts(A,B,C,ms,U,P)==8
for p in (1009,1013):
    data=setup(A,B,C,ms,U,p,123)
    D,R,e,n,dr=reduced(data,ms,U,P,p)
    dim,orig=dense(data,ms,U,P,p)
    assert (D,R,e,dim,orig)==(22,20,0,75,74)
    print('EXCLUDED (3,5,5)',p,'all 8 cuts pass; reduced',R,'/',D,'original',orig,'/',dim)
