from collections import Counter
Y=5
def covers(a,b,c):
 L=a+b-2;r=a*b-2*L-Y;K=r-2*c;P=c-K;u,v=divmod(L,Y)
 assert r==(a*b*c+L+c-1)//(L+c) and K>0
 h=(P+K-1)//K
 e1=(a-3)*(b-3)>=2*h+3
 e2=(a-2)*(b-5)>=2*h
 if a>=6 and L>=25:return "weighted-projected"
 if c==L:return 'boundary'
 if (a>=10 and u>=5 and P>=2*K and (a-4)*(b-4)>=2*u+8):return 'packet'
 if c<=K*u and P>=2*K and e1 and e2:
  if a>=8 and L>=20:return 'ordinary'
  if b>=20 and Y*h<=b-1:return 'project'
  if b>=8 and Y*h<=b-5:return 'unsplit'
 if c>K*u and a>=8 and u>=5 and P>=2*K:
  if v==1 and e1 and e2:return 'low'
  if v==4 and (a-4)*(b-4)>=2*u+5:return 'high'
 return ''
def maxc(a,b):
 L=a+b-2;E=2*L+Y;r=a*b-E
 c=min(r*L//E,(a-1)*(b-1)-1)
 return c if b<c and c*(E+1)>(r-1)*L else 0
def cases():
 for a in range(5,15):
  N=a-2
  B=max(( (5*N-1)//2+5 )*(2*N+5), (5*(2*N+5)*(N+2))//2-N+2)
  for b in range(a,B+1):
   c=maxc(a,b)
   if c and not covers(a,b,c):yield (a,b,c,Y)
if __name__=='__main__':
 l=list(cases());print('TOTAL',len(l),Counter(x[0] for x in l));print(sorted(l,key=lambda x:x[0]*x[1]*x[2],reverse=True)[:20]);print(Counter((x[0],(x[0]+x[1]-2)%5) for x in l));print(l)
