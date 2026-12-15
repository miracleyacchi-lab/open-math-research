import random
from math import comb
P=1009
def rank(xs,n):
    A=[[v%P for v in z] for z in xs]
    row=0
    for j in range(n):
        i=next((i for i in range(row,len(A)) if A[i][j]),None)
        if i is None: continue
        A[row],A[i]=A[i],A[row]
        k=pow(A[row][j],-1,P)
        A[row]=[(v*k)%P for v in A[row]]
        for i in range(row+1,len(A)):
            q=A[i][j]
            if q: A[i]=[(a-q*b)%P for a,b in zip(A[i],A[row])]
        row+=1
        if row==len(A): break
    return row
def mixed(x,y,a,b):
    return [(x[i]*y[a+j]+y[i]*x[a+j])%P for i in range(a) for j in range(b)]
def ex(n,*ks):
    z=[0]*n
    for k in ks: z[k]=1
    return z
rng=random.Random(85656)
checks=0
for a in range(2,7):
  for b in range(a,a+3):
    for ua in range(a+1):
      for vb in range(b+1):
        for g in range(min(a-ua,b-vb)+1):
          J=[ex(a+b,i) for i in range(ua)]
          J += [ex(a+b,a+i) for i in range(vb)]
          J += [ex(a+b,ua+i,a+vb+i) for i in range(g)]
          m=len(J); n1=ua+g; n2=vb+g
          if not J: continue
          assert rank([mixed(x,y,a,b) for x in J for y in J],a*b)==n1*n2-comb(g,2)
          # Wide extension and an extension internal to the graph, so both types of flags occur.
          for pool in (list(range(a+b)),list(range(ua,ua+g))+list(range(a+vb,a+vb+g))):
            C=J[:]
            if pool:
              for j in range(rng.randrange(min(6,len(pool))+1)):
                z=[0]*(a+b)
                for i in pool:z[i]=rng.randrange(P)
                C.append(z)
            d0=a+b-rank(C,a+b)
            ac=rank([z[:a] for z in C],a)
            bc=rank([z[a:] for z in C],b)
            qs=[z[ua:a]+z[a+vb:] for z in C]
            graph=[ex(a+b-ua-vb,i) for i in list(range(g))+list(range(a-ua,a-ua+g))]
            ss=rank(qs,a+b-ua-vb)+2*g-rank(qs+graph,a+b-ua-vb)-g
            assert 0<=ss<=g
            formula=ua*bc+ac*vb-ua*vb+g*(a+b-d0-m)+comb(g+1,2)-comb(ss+1,2)
            assert rank([mixed(x,y,a,b) for x in J for y in C],a*b)==formula
            assert formula>=n1*b+a*n2-n1*n2-max(n1,n2)*d0
            checks+=1
arith=0
for m in range(3,1003):
  a=20*m; L=2*a-2; R=300*m*m; e=9*m; K=10*m+1
  assert (K-1)*(2*a-(K-1))==R and K*(2*a-K)>R
  new=lambda k:(2*k-e+1)*(R-e)-e*(k*(L-k)-e)
  assert new(K)>0 and new(K)==600*m**3+882*m*m and new(K+1)>new(K)
  assert 2*K*(R-e+1)-e*a*a-(e-1)*R==-300*m**3+720*m*m+2*m+2<0
  arith+=1
print({"joint_hessian_flag_GF1009_controls":checks,"unbounded_auxiliary_margin_formula_controls":arith,"actual_H3_tangent_checks":0})
