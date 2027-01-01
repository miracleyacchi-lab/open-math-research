from sympy import factorint
for b in range(1,121):
    z=2**b+1
    for p,t in factorint(z).items():
        if t==1 and p%4==1 and len(factorint(z//p*((p+1)//2)))==1:
            print(b,p,factorint(z//p*((p+1)//2)))
