"""Integer checks for the remaining case with repeated 5 and 11."""
from three import prime

def forced(x,r,path):
    assert prime(r) and all(prime(y) for y in path)
    assert pow(x,r,path[0])==path[0]-1
    assert all((y+1)%z==0 for y,z in zip(path,path[1:]))
    assert path[-1]%3==2 and path[-1]>11

if __name__ == '__main__':
    for x,cut,proofs in [
        (5,43,[(7,[29]),(13,[5227,1307]),(19,[761]),(31,[1303,163,41]),(37,[9103,569])]),
        (11,37,[(7,[1623931,2243]),(13,[53]),(19,[191]),(31,[311])])]:
        assert [r for r,w in proofs]==[r for r in range(7,cut,6) if prime(r)]
        for r,w in proofs:
            forced(x,r,w)
        print("base",x,"prime divisors of exponent at least",cut)
    assert pow(11,1,5)==1 and pow(5,5,11)==1
    assert pow(2,5,11)==10 and pow(2,10,11)==1
    assert all((a**4-a**3+a*a-a+1)%11 for a in range(11) if (a+1)%11==0)
    print("OK")
