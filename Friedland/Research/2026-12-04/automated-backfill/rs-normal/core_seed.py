"""Independent integer Bareiss determinant and modular inverse for the only finite core."""
def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):out[i+j]+=x*y
    return out

def bareiss(A):
    A=[r[:] for r in A];n=len(A);sign=prev=1
    for k in range(n-1):
        j=next((i for i in range(k,n) if A[i][k]),None)
        if j is None:return 0
        if j!=k:A[k],A[j]=A[j],A[k];sign=-sign
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=A[i][j]*pivot-A[i][k]*A[k][j]
                assert num%prev==0;A[i][j]=num//prev
        for i in range(k+1,n):A[i][k]=0
        prev=pivot
    return sign*A[-1][-1]

def inverse(A,p):
    n=len(A);M=[[x%p for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if M[i][j]);M[j],M[k]=M[k],M[j]
        M[j]=[x*pow(M[j][j],-1,p)%p for x in M[j]]
        for i in range(n):
            if i!=j:
                c=M[i][j];M[i]=[(x-c*y)%p for x,y in zip(M[i],M[j])]
    B=[row[n:] for row in M]
    assert all(sum(A[i][k]*B[k][j] for k in range(n))%p==int(i==j) for i in range(n) for j in range(n))
    return B

if __name__=='__main__':
    U=[2,3,5,7];V=[11,13,17,19];A=[]
    for i in range(4):
        P=[1]
        for j in range(4):
            if j!=i:P=mul(P,[-U[i]*V[j],1]);P=mul(P,[-U[j]*V[i],1])
        A.extend([P+[0],[0]+P])
    det=bareiss(A);assert det==-89578605362451432949607499694080000
    p=1009;B=inverse(A,p);print('INTEGER_DET',det,'MOD_1009',det%p)
    print('MATRIX',[[x%p for x in row] for row in A]);print('RIGHT_INVERSE',B)
    print('INDEPENDENT_CORE_CHECK_OK')
    def mat(M):return '!!['+';\n  '.join(', '.join(map(str,row)) for row in M)+']'
    lean='''import Mathlib

namespace ResearchVerification

/-- Disjoint shifted monomial intervals. Auxiliary, not the original conjecture. -/
theorem rsSeparatedMonomials (d i j x y : ℤ)
    (hd : 0 < d) (hij : i < j) (hx : 0 ≤ x ∧ x < d) (hy : 0 ≤ y ∧ y < d) :
    2 + i*d + x < 2 + j*d + y := by
  have hh : i + 1 ≤ j := by omega
  have hm := mul_le_mul_of_nonneg_right hh (le_of_lt hd)
  nlinarith only [hm, hx.2, hy.1]

/-- The explicit central four-label coefficient matrix, reduced mod 1009. -/
def rsCore4Matrix : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  '''+mat([[x%p for x in row] for row in A])+'''

def rsCore4Inverse : Matrix (Fin 8) (Fin 8) (ZMod 1009) :=
  '''+mat(B)+'''

/-- Exact right-inverse certificate; no native computation axiom is invoked. -/
theorem rsCore4RightInverse : rsCore4Matrix * rsCore4Inverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end ResearchVerification

#print axioms ResearchVerification.rsSeparatedMonomials
#print axioms ResearchVerification.rsCore4RightInverse
'''
    open('ResearchVerification/Friedland/RSNormalCore.lean','w').write(lean)
