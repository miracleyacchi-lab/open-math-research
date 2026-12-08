# Consequence for arbitrary odd near-balanced rectangles
For odd a>=9, a<=b<=c<=b+a-4, put d=a+b+c-2, r=ceil(abc/d), L=b+c-2, p=(a-3)/2, T=floor(2r/a), U=floor(3r/a), k=r-pT-U. Then 2<=T<=b, U>=b, 2U<=3b-2 and 0<=k<=p. Indeed 2bc/d<=b and 2r/a<b+1; d<3c, so 2r/a>2b/3. Likewise 3bc/d>=b. Finally

    3b-2U > 3b(a+b-c-2)/d-6/a
           >= 6b/(2b+2a-6)-6/a
           >= 3a/(2a-3)-6/a > 1,

where the last strict inequality is equivalent to (a-3)(a-6)>0. As the left side is an integer, it is at least 2, so the new uniform theorem applies without any density cap. The floor remainders sum to k, an integer between 0 and p.

Using the exact pair theorem and the uniform triple theorem, the original partial tangent map after assigning T pure points to each pair, U to the triple and using all r first arms has exact generic conormal dimension

    delta=p*[2(bc-r)-LT]_+ + [3(bc-r)-LU]_+ <= kL.

The same slack calculation as the square proof gives the inequality. Thus all such rectangles reduce to a common long-arm injectivity problem on k points. This is not a full-span theorem when k>0; no general statement beyond c=b+a-4 is inferred. For k=0, exact expected generic rank and the bounded witness via an original degree<=2abc minor follow. The strip includes every square for a>=9. Compared to the previous restriction 11c<=10(a+b-2), this eliminates the local density obstruction in the near-balanced region except the two outermost widths c=b+a-3,b+a-2. Other existing results may cover them.
