import sympy as s
W=[s.Matrix([1,0]),s.Matrix([0,1]),s.Matrix([1,1])]
X=s.eye(3);Y=s.Matrix([[6,2,9],[9,0,1],[1,1,5]]);E=s.eye(2)
M=s.Matrix.hstack(*[s.kronecker_product(X.row(i).T,W[i],E.col(j)) for i in range(3) for j in range(2)],*[s.kronecker_product(Y.row(i).T,E.col(j),W[i]) for i in range(3) for j in range(2)])
assert M.det()==378 and Y.det()==-13 and M*(378*M.inv())==378*s.eye(12)
count=0
for a in range(9,38):
    U=(a+2)//2;D=a-3-U;assert D>0;T=((a-2)*U+D-1)//D
    for m in range(a,T):
        r=(a*m*m+a+2*m-3)//(a+2*m-2);q=r//a;u=m-2*q;d=2 if a%2==0 else 3
        assert 2*r<=a*m and (r-q>=(m-q)*(m-q+1)//2 or r-d*q>=u*(m+1)//2)
        count+=1
assert count==375
print('det=378, scaled inverse exact; 375/375 bounded arithmetic cases passed')
