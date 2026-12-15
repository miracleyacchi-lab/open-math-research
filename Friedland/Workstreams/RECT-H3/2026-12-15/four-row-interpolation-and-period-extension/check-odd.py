from collections import Counter
cnt=Counter()
for b in range(4,501):
 for c in range(b+1,3*(b-1)):
  L=b+c+2;r=(4*b*c+L-1)//L
  if r%2==0: continue
  m,n=r//2,r//2+1
  assert b<=m<n<c and 3*b-r>=2
  u=m*(m-b+2)-(2*b-n)*(c-n)
  v=n*(n-b+2)-(2*b-m)*(c-m)
  z=r*L-4*b*c
  assert u+v==z and u-v==3*b+c-2*r-2
  assert (min(u,v)>=0)==(z>=abs(3*b+c-2*r-2))
  cnt["accepted" if min(u,v)>=0 else "outside_gate"]+=1
for j in range(10000):
 b,c,r=30*j+10,60*j+20,80*j+25
 L=b+c+2
 assert 4<=b<c<3*(b-1) and r==(4*b*c+L-1)//L
 assert r*L-4*b*c==10*j and abs(3*b+c-2*r-2)==10*j+2
print(dict(cnt), 'plus 10000 exact arithmetic examples from the outside-gate family')
