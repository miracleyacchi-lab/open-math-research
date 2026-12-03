# Independent integer-only cross multiplication of the core gap and charge comparisons,
# plus a complete residue-class verification of the case split and count.
import json
counts={}
def ok(k,a):
    assert a,k
    counts[k]=counts.get(k,0)+1
for d in range(6,1025):
    z=2**d
    # U=24 z^2/((3z-1)(8z-5)); lower linear bound=1+63/(64z).
    ok('gap_cross_product',24*z*z*64*z < (3*z-1)*(8*z-5)*(64*z+63))
    # 1+x-x^3/(1-x) >= 1+63*x/64.
    ok('lower_cross_product',64<=z*(z-1))
for T in (1,2,3):
    p=5**T; n=4**T
    ok('normalization_window',p*256>n*257 and p*257<2*n*256)
    ok('neighbor_below',p*257<2*n*256)
    ok('neighbor_above',p*256>n*257)
    if T==1: ok('charge1',p*256*33>n*257*40)
    else: ok('charge23',2*p*256>3*n*257)
# 2^t modulo 3 and 5 depends on t mod4. q ordinary unit residue except q=3,5.
for t in (4,5,6,7):
    for q in (1,7,11,13,17,19,23,29,3,5):
        for j in range(4):
            d3=2**t*q**j%3; d5=2**t*q**j%5
            hit=d3==2 or d5 in (1,4) or q==3
            if t%2==0 and q==5:
                if j%2: ok('exception_odd',hit)
            elif j%2==0: ok('even_hit',hit)
        ok('first_hit',(2**t)%3==2 or (2**t)%5 in (1,4))
# Count progressions without iterating packet exponents; maximum allowed number of charged packets.
for m in range(1,1001):
    ok('even_count',2*((m+1)//2)>=m)
    ok('odd_plus_first_count',2*(1+m//2)>=m)
for d in range(10,100):
    if d%2==0 and d%5:
        residues={(2*(2**d-1)*2**i+1)%11 for i in range(10)}
        ok('complete_orbit',len(residues)==10 and 0 in residues)
print(json.dumps({'status':'PASS','counts':counts},sort_keys=True,indent=2))
