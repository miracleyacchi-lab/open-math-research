from collections import Counter
def covers(a,b,c):
    Y=4;L=a+b-2;r=a*b-2*L-Y;K=r-2*c;P=c-K
    assert r==(a*b*c+L+c-1)//(L+c) and K>0
    u,v=divmod(L,4);h=u-1
    k=(P+K-1)//K
    if a==5 and ((b%2==0 and b>=22) or (b%2 and b>=47)):return True
    if 5<=a<=6 and P>=2*K and 4*k<=min(b-5,L-4) and b>=8 and (a-3)*(b-3)>=2*k+3 and (a-2)*(b-5)>=2*k:return True
    if c==L:return True
    if P>=2*K and a>=7 and L>=16 and c<=K*u and (a-3)*(b-3)>=2*k+3 and (a-2)*(b-5)>=2*k:return True
    if c<=K*u:return False
    if v==1 and a>=7 and u>=5 and P>=2*K and (a-3)*(b-3)>=2*k+3 and (a-2)*(b-5)>=2*k:return True
    if v==2 and a>=9 and L>=20:return True
    if v==3 and a>=7 and u>=5 and P>=2*K and (a-4)*(b-4)>=2*u+5:return True
    return False
def missing():
 for a in range(5,17):
  for b in range(a,141):
   L=a+b-2; E=2*L+4;r=a*b-E
   c=min(r*L//E,(a-1)*(b-1)-1)
   if c<=b or c* (E+1)<=(r-1)*L:continue
   if not covers(a,b,c):yield a,b,c
if __name__=="__main__":
 a=list(missing())
 print(len(a),Counter(x[0] for x in a))
 for j in sorted(set(x[0] for x in a)):print(j,[x for x in a if x[0]==j])
