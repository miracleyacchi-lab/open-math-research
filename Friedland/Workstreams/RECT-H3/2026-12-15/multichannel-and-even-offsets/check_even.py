"""Finite exact format and capacity replay; not actual tangent-rank computation."""
count=0
for s in range(2,202,2):
  k=s//2+1
  for n in [40*s,40*s+1,40*s+37,100*s,10**25+s]:
    lo=((3*s+4)*n+3)//4;hi=(7*s+8)*n//8
    for b in {lo,lo+1,(lo+hi)//2,hi-1,hi}:
      a=n+2;L=b+n;r=n*b-s;E=2*b+s;N=b-s;c=(n*L-n*k-s-2)//2
      assert b<c<(a-1)*(b-1)
      assert 0<=r*L-c*E<L+c
      q=max(0,(3*c-r-2*(n-1)+2*n-1)//(2*n))
      d=n-1-k
      assert n-2-2*s>=0 and q<=N
      assert N-q-1>=d and (2*s+1)*q<=N*k+s*(n-2)
      assert 2*c-r<=n*(n-k)-2 and 3*c-r<=2*(n-1+n*q)
      count+=1
print('Even offsets:',count,'exact arithmetic profiles PASS')
