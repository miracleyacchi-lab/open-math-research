"""U2 residual census after r1328 (superset).  Input: census_after1326.csv (stage 5).
Filters applied on top of the stage-5 census:
  r1327/r1328 bands: paid native widths (U2PaidLargeDIncludingZeroAnchors1225, p in Fin(b+1)),
    a>=12 second-leaf theorem (12<=a, 49<=b, b<=d), ClaudeChart.Chart;
  negated hits ported: half/even/odd/unit/partial/freePeriod (band91, fiveGap: specific formats outside L+5<=c);
  not ported (kept, so superset): twoSlot/hybrid/arbitraryColour (need d+1<=b, empty for d>=b),
    effectiveFloorRawPeriod (field condition);
  scope layers ported: usableStrongZ (pay5Z..pay8Z, middleZ; EightZ.margin omitted), wide1161,
    ready1241 (Corr715), paid1127 (first disjunct);  hard with the three pencil gates;
  not ported: base1030 inner chain (Unified93.second ...), Appendix V/R tables, at1126, positive constraints.
Usage: python3 residual_after1328.py census_after1326.csv outdir"""
import sys, os, numpy as np, pandas as pd
def cdiv(x,y): return -(-x//y)
def native(b,d,E,h,r):
    return any(cdiv(p*d,E)*r<=p*h for p in range(1,b+1))
def chart_ok(a,b,c,r,E,d):
    if d<=0: return False
    L=a+b-2
    if not(E+4<=r and E*E<=r*d and E*E<=r*L and E<=3*b): return False
    for n in range(0,a):
        for m in range(0,a):
            k=n+2+m; o=n+2+m*(n+1)
            if o>a or k>a: break
            j=a-o; B=b-k
            if B<=0 or k<3 or k>b or j==0: continue
            u=E-(n+1)*B
            if not(0<=u<=B): continue
            T=max(k, cdiv((a-1)*k,j))
            if T*(n+2)>B or not(k-1<=b-(k-1)): continue
            if (b-(k-1))*E*E <= k*(b-(k-1)-(k-1))*d*L: return True
    return False
def hits(a,b,c,r,E,d):
    L=a+b-2; h=r-c; out=[]
    if d<=0: return out
    if d%2==0 and d//2>=2:
        s=d//2
        for m in range(max(5,s),(b-1)//2+1):
            if s*(2*m+1)==E: out.append('half'); break
        for m in range(max(5,s),(b-1)//2+1):
            if s*(2*m+1)<=E and 2*r<=(2*m+1)*h: out.append('even'); break
    if d%2==1 and (d-1)//2>=2:
        s=(d-1)//2
        for m in range(max(5,s),(b-2)//2+1):
            if d*m+s+1<=E and 2*r<=(2*m+1)*h: out.append('odd'); break
    for k in range(3,d+1):
        if d%k: continue
        s=d//k
        if s<2: continue
        for m in range(max(k+3,s),(b-1)//k+1):
            if s*(k*m+1)<=E and k*r<=(k*m+1)*h: out.append('unit'); break
        done=False
        for p in range(2,k):
            for m in range(max(k+p+2,p*s),(b-p)//k+1):
                if s*(k*m+p)<=E and k*r<=(k*m+p)*h: out.append('partial'); done=True; break
            if done: break
    if d+1<=b:
        for k in range(1,(d-1)//2+1):
            for p in range(1,k):
                S=cdiv(d*p,k)
                if any(d*m+S<=E and k*r<=(k*m+p)*h for m in range(max(k+p+3,S),(b-p)//k+1)):
                    out.append('free'); return out
    return out
def band6Z(l,E,r,b,c):
    return E+4<2*b and ((29*l<=20*E and (E+c-r+5)**2+4*r+80<=20*l) or (((3*l-2*E+1)//2+17)**2<=l) or 3*l<=2*E)
def end7Z(l,E,r,b,c): return E*l<=(r-E)*(4*l-E) or 50*E<=129*b or 12*l<=7*c
def thrY(a): return 90 if a==8 else 98 if a==9 else 116 if a==10 else 144
def usableZ(a,b,c,E,r,d,l):
    if a==5 and 700<=b and b<6*d and 4*d+11<=b: return True
    if a==6 and ((700<=b and b<6*d and 3*d+10<=b) or (260<=b and band6Z(l,E,r,b,c)) or (44<=b and d>0 and 24*d<=max(0,2*d-l)*max(0,l-d))): return True
    if a==7 and ((2*b+16<=E and ((300<=b and end7Z(l,E,r,b,c)) or (57<=b and 3*E<=7*b))) or (900<=b and 8*b<=25*d and 2*d<=l) or (111<=b and l<=3*d and E+4<2*b)): return True
    if a==8 and ((57<=b and 14*b<5*E and E<=3*b and (231*E<=650*b or E+6==3*b or E*l<=(r-E)*(4*l-E))) or (90<=b and l<=4*d and 599*l<=325*c)): return True
    if 8<=a<=11 and E<=3*b and ((thrY(a)<=b and l<=(a-4)*d and (a!=8 or 5*E<=14*b)) or (57<=b and 4*l<=3*E and (a!=8 or 3*E<=a*b))): return True
    return False
def wide1161(a,b,c,E,d,l):
    return (a==6 and 44<=b and d>0 and 24*d<=max(0,2*d-l)*max(0,l-d)) or (a==7 and 111<=b and l<=3*d and E+4<2*b) or (8<=a<=11 and 57<=b and l<=3*d and d<=l)
def corr715(a,b,E,r,d,L):
    if d<=0 or r<=E: return False
    k=max(cdiv(E*E,d*L), cdiv(E*r,d*(r-E))); t=cdiv(k,a-2); D=d+a-2
    return d<=L and 2*E<=r and t*D<=max(0,b-k) and D+t*d<=max(0,b-k)
def paid1127(a,b,E,d,L): return 12<=a and E<=3*b and ((57<=b and L<=3*d) or (111<=b and 3*L<=10*d))
def Lf(x,y): return x+y-2
def gate(a,b,c,r):
    if not(a<=b and c>=2 and c%2==0): return False
    sl=min(a, r//(c//2)); return sl>=3 and 2*a*b<=2*r+sl*Lf(a,b)
def oddgate(a,b,c,r):
    if not(a<=b and c%2==1): return False
    return any(2*a*b<=2*r+t*Lf(a,b) and (c//2)*t+u<=r and r>=u and (a-u)*(b-u)<=r-u for t in range(3,a+1,2) for u in range(0,a+1))
def mixgate(a,b,c,r):
    if not(a<=b and c>=3 and c%2==1): return False
    return any(2*a*b<=2*r+t*Lf(a,b) and ((c-3)//2)*t+3*u<=r and a*b<=r+u*Lf(a,b) for t in range(3,a+1,2) for u in range(0,a//2+1))
def pencil(a,b,c,r): return gate(a,b,c,r) or oddgate(a,b,c,r) or mixgate(a,b,c,r)
def hard(a,b,c,r):
    E=a*b-r
    return not(E%a==0 or E%b==0 or pencil(a,b,c,r) or pencil(a,c,b,r) or pencil(b,c,a,r))
def main(src,out):
    df=pd.read_csv(src); R=df[df.closed_by_bandModel==0].copy()
    R['h']=R.r-R.c; R['L']=R.a+R.b-2
    Z=list(zip(R.a,R.b,R.c,R.r,R.E,R.d,R.h,R.L))
    R['band1328']=[ (b-a+2<=d<b and d>0 and native(b,d,E,h,r)) or (a>=12 and b>=49 and d>=b) or chart_ok(a,b,c,r,E,d) for a,b,c,r,E,d,h,L in Z]
    R['hit']=[bool(hits(a,b,c,r,E,d)) for a,b,c,r,E,d,h,L in Z]
    R['layers']=[usableZ(a,b,c,E,r,d,L) or wide1161(a,b,c,E,d,L) or corr715(a,b,E,r,d,L) or paid1127(a,b,E,d,L) for a,b,c,r,E,d,h,L in Z]
    R['hard']=[hard(a,b,c,r) for a,b,c,r,E,d,h,L in Z]
    R['residual']=~R.band1328 & ~R.hit & ~R.layers & R.hard
    R['zone']=np.where(R.d>=R.b,'hi',np.where(R.d>=R.b-R.a+2,'mid','low'))
    os.makedirs(out,exist_ok=True)
    R[R.residual].groupby(['a','zone']).size().unstack(fill_value=0).to_csv(f'{out}/residual_by_a_zone.csv')
    print('census',len(R),'residual',int(R.residual.sum()))
if __name__=='__main__': main(sys.argv[1], sys.argv[2])
