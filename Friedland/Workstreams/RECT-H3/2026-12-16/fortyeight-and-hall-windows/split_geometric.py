#!/usr/bin/env python3
"""Finite split-ladder check only: actual full maps, leading rows and receiver slots."""
from random import Random
P = 1009

def inv(A):
    n = len(A)
    T = [list(x)+[int(i==j) for j in range(n)] for i,x in enumerate(A)]
    assert all(len(x)==2*n for x in T)
    for i in range(n):
        j = next(j for j in range(i,n) if T[j][i])
        T[i], T[j] = T[j], T[i]
        c = pow(T[i][i], -1, P)
        T[i] = [x*c%P for x in T[i]]
        for j in range(n):
            if j != i:
                T[j] = [(x-T[j][i]*y)%P for x,y in zip(T[j],T[i])]
    return [x[n:] for x in T]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%P

def project(B,y):
    m = len(y)-len(B)
    return [(t-dot(x,y))%P for x,t in zip(B,y[m:])]

def leading(U,V,i,j):
    # Raw monomial exponents in order (tau, rho), then signed leading coefficient.
    assert U[i]!=U[j] and V[i]!=V[j]
    t = j if V[j]<V[i] else i
    r = j if U[j]<U[i] else i
    return tuple(v-u for v,u in zip(V[t],U[r])), t, (1 if t==r else -1)

def check(d,seed):
    K,m,a = d+1,2*d+1,d+4
    b,c = m+K,4*m
    R,L = a*m,a+b-2
    assert 4<=a<=b<c<(a-1)*(b-1) and R*(L+c)==a*b*c
    rng = Random(seed)
    B = [[[rng.randrange(P) for _ in range(m)] for _ in range(K)] for _ in range(a)]
    Y = [[[int(j==i) for j in range(m)]+[x[i] for x in b0]
          for i in range(m)] for b0 in B]
    U = [(K*d,K-j) for j in range(1,K+1)]+[(K*(d-h),0) for h in range(1,d+1)]
    V = [(d+1,j) for j in range(1,K+1)]+[(h,0) for h in range(1,d+1)]
    slots = [[[] for _ in range(2*m)] for _ in range(a)]
    mixed = 0
    for owner in range(a):
        # Actual full map P_{owner+1}Y_owner; kernel bases depend on this map.
        F = list(zip(*(project(B[(owner+1)%a],y) for y in Y[owner])))
        for i in range(m):
            terms = {j:leading(U,V,i,j) for j in range(m) if i!=j}
            S = sorted(terms,key=lambda j: (terms[j][0],j))[:d]
            C = [j for j in range(m) if j not in S]
            D = inv([[x[j] for j in C] for x in F])
            for side in range(2):
                g = (owner+2+side)%a
                slots[g][side*m+i].append(project(B[g],Y[owner][i]))
            for s in S:
                w = [int(j==s) for j in range(m)]
                for j,x in zip(C,D):
                    w[j] = -dot(x,[row[s] for row in F])%P
                assert all(dot(x,w)==0 for x in F)
                v = min(terms[j][0] for j in terms if w[j])
                J = [j for j in terms if w[j] and terms[j][0]==v]
                sides = {int(terms[j][1]>=K) for j in J}
                assert sides=={int(i>=K)}
                side, = sides
                if len(J)>1:
                    assert side==1 and all(j<K for j in J)
                    mixed += 1
                g = (owner+2+side)%a
                coeff = [w[j]*terms[j][2] for j in J]
                y = [dot(x,coeff) for x in zip(*(Y[owner][j] for j in J))]
                slots[g][side*m+i].append(project(B[g],y))
    assert mixed==a*d*(d+1)//2
    for g in range(a):
        # All 2m labels reserved; fill the m deficient slots by distinct actual
        # ordinary labels. Slot choices witness separate receiver rank opens.
        spare = [s for s in slots[g] if len(s)==1]
        assert len(spare)==m
        for h in range(4,a):
            for s,y in zip(spare,Y[(g-h)%a]):
                s.append(project(B[g],y))
        for s in slots[g]:
            assert len(s)==K
            inv(s)
    print('d',d,'format',a,b,c,'seed',seed,'mixed rows',mixed,'full slots',a*2*m)

if __name__=='__main__':
    assert __debug__
    for d in range(1,6):
        check(d,7)
