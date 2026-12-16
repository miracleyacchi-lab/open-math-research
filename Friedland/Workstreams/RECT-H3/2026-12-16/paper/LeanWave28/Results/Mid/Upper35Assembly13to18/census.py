import collections
def entries():
 for a in range(13,25):
  for b in range(35,65):
   l=a+b-2
   for E in range(3*b+1,a*b*l//(3*l-5)+1):
    r=a*b-E
    c=min((a-1)*(b-1)-1,r*l//E)
    k=max(2*l-5,(r-1)*l//(E+1)+1)
    if k<=c:yield (a,b,c),(r,E,c-k+1,r*l-c*E)
def easy(a,b,c,r):
 if b*c<=r+r//a*(b+c-2) or a*c<=r+r//b*(a+c-2):return 1
 if a*b<=r+min(r//c,a//2)*(a+b-2):return 2
 if c%2==0 and 2*a*b<=2*r+min(2*r//c,a)*(a+b-2):return 3
 return 0

known=[(a,b,c,r,E,w,s) for (a,b,c),(r,E,w,s) in entries() if 13<=a<=18]
special=[p for p in known if not easy(*p[:4])]
counts=[len(known),len(special),sum(p[5] for p in known),sum(p[5] for p in special)]
assert counts==[19124, 17117, 25333, 22599]
print('endpoints, split endpoints, triples, split triples:',counts)
