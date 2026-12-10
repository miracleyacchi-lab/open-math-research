from itertools import product

def check():
    cases = prefixes = 0
    for h,t in [(3,3),(4,4),(5,5),(6,8)]:
        for k,l,j,s,e in product(range(9),range(9),range(3),range(8),range(3)):
            if h == 6 and k:
                continue
            U = 3*l+j
            b = h+3*k+2*U
            T = t+3*k+3*U
            c = b+3*s+e
            C = 3*h*h-t*(2*h+1)
            v = 3*h-2*t
            early = 6*k+9*k*(k-1)+6*h*k+6*k*U+3*l*(2*v-3)+3*s*(3*h-t+6*k+3*U)+e*(6*k+9*l)
            last = C+j*(2*v-3)+e*(3*h-t+3*j)
            assert early >= 0 and last >= 0 and early%3 == 0
            assert early+last == 3*b*c-T*(b+c+1)
            cases += 1
            K = early//3
            for E in {0,1,max(K-1,0),K,K+1,K+last//3,K+(last+2)//3,K+(last+2)//3+1}:
                assert min(3*E,early+last) == 3*min(E,K)+min(3*max(E-K,0),last)
                prefixes += 1
    assert (cases,prefixes) == (18144,134955)
    print("sector partitions",cases,"prefix cases",prefixes)

if __name__ == "__main__":
    check()
