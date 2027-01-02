"""Sanity checks only. The universal argument is in split.md."""
assert {pow(2,j,11) for j in range(10)} == set(range(1,11))
for m in range(29,1002,2):
    h=(m+1)//2
    a,b=2**m-2**h+1,2**m+2**h+1
    assert a*b==4**m+1 and 487*b<488*2**m
    assert 2**(h-1)*(2**h-2)+1==a
    if (h-1)%10:
        assert any((2**i*(2**h-2)+1)%11==0 for i in range(10))
    else:
        u=2**((h-1)//5)
        p=2**(h-2)*(2**h-2)+1
        assert 1<u*u-u+1<p and p%(u*u-u+1)==0
print('OK')
