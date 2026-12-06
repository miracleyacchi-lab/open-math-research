from fractions import Fraction
import json
n=0
for b in range(16,1002,2):
    assert 2*b*b+6*b+8 <= 4*2**(b//2)
    assert 2*(2*b*b+6*b+8) >= 2*(b+2)**2+6*(b+2)+8
    n+=1
for A in range(1,10001):
    ceil_log=(8*A-1).bit_length()
    b=max(16,2*ceil_log+2)
    assert Fraction(2*b*b+6*b+8,2**b)<Fraction(1,2*A)
    assert 2**b<=max(65536,1024*A*A)
print(json.dumps({'even_b_checks':n,'integer_A_checks':10000},sort_keys=True))
