# Replays the exact family arithmetic, not the geometric proof.
for d in range(20,10020):
    b=4*d+2;c=2*d*d-2*d-6;a=6*d*d-10*d-18;r=a*(2*d+1)//2;S=b+c-2;Q=a//2
    X=b*c-r-d*S+d*(d-1);Y=b*c-r-(d+1)*S+d*(d+1)
    B=d*d-2;H=3*d-12;E=(a+9)//10
    assert 3<=b<=c<=a<=(b-1)*(c-1) and r*(a+b+c-2)==a*b*c and r%2 and X==2*d*d-3 and Y==3
    assert H>=d+1 and c>=d+2+E+B and (d+3)*B+d+4<=H*(c-d-1)-(H-1)*d and B<a
    assert Q*(X+Y)==Q*d*(d-1)+Q*d*(d+1)
print('FAMILY 10000 arithmetic instances')
