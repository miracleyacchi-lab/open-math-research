from math import gcd

def uni(a,b,c,r):
  m=r//a;k=b-m
  if not (0<m<b<=2*m<c and c<a*m and b*c<=r+m*(b+c-2)): return False
  if k ==1: d=(c-1)//m-1
  else: d=min((m-1)//(k-1),(c-1)//m-1)
  n=m-d*(k-1);e=c-m*(d+1)
  return 1<=d<=a-2 and k+n-1<=m and (e<=m or n<=k) and m+d*m+m+(k*e-min(n*m,k*e))<=r

def matching(a,b,c,r): return b*c <= r+min(b//2,c//2,r//a)*(b+c-2)
def zero(a,b,c,r):
  for t in range((b*c-r+b+c-3)//(b+c-2),r//a+1):
    d=b-t-1
    if d<=0 or (t-1)%d: continue
    q=(t-1)//d
    if 0<q<a and (q+1)*t<=c: return True
  return False

def route(a,b,c):
  l=a+b-2;r=(a*b*c+l+c-1)//(l+c)
  if (c>=l and (r%a==0 or r%b==0)): return 'div'
  if any(matching(x,y,z,r) for x,y,z in [(a,b,c),(b,a,c),(c,a,b)]):return 'match'
  if any(zero(x,y,z,r) for x,y,z in [(a,b,c),(b,a,c),(c,a,b),(a,c,b),(b,c,a),(c,b,a)]):return 'zero'
  if uni(a,b,c,r): return 'new_a'
  if uni(b,a,c,r): return 'new_b'
  return 'other'
if __name__=='__main__':
  from collections import Counter
  for sub in [0,1,2,3]:
    cnt=Counter(); ex=[]
    for a in range(13,25):
      for b in range(a,66):
        l=a+b-2
        for c in range(l+5,(a-1)*(b-1)):
          if a*b*l//(l+c)<=3*b: break
          if (3 if b>=65 else 0 if c<=2*l-6 else 1 if b<=34 else 2)!=sub: continue
          tag=route(a,b,c)
          cnt[tag]+=1
          if tag.startswith('new') and len(ex)<6: ex.append((a,b,c,tag))
    print(sub,cnt,ex)
