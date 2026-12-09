from fractions import Fraction as F

for b,g in [(2,5),(5,2)]:
    for L in [1,2,4,8,16,32,64,128]:
        S = sorted({F(b)**j*g**c for c in range(1,L+1)
                    for j in range(-3*L-4,4)
                    if F(1,3)<=F(b)**j*g**c<=6})
        assert 1 not in S
        D = min([F(1)]+[abs(s-1) for s in S]+[y-x for x,y in zip(S,S[1:])])
        J = 1
        while 2**J*D<256:
            J+=1
        assert 6*D/32+F(12,2**J)<D
        print(b,L,len(S),J)
print('PASS: signature separation constants, finite controls only')
