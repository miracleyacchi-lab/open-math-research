from fractions import Fraction as F
from math import lcm,prod
import json
def ceil(x): return -((-x.numerator)//x.denominator) if isinstance(x,F) else x
def nearint(x): return (x+F(1,2)).numerator//(x+F(1,2)).denominator
def affine(f):
 T=f+2;W=f+1;ell=f;t=1;Acoef=W
 # Deterministically very small positive kappa/u to satisfy conservative finite geometry.
 U=T*10**20
 ku=F(T,U)
 kap1=T;u1=U;n1=1;m1=U//T;G1=T*(U+W);q1=W*U+ell*T;D1=(T+1)*(U+W)
 lam=F(1,T)
 af=F(kap1,T*G1)-1/(lam+1)
 rstep=T*af; Q=rstep.denominator
 desired=F(W,3*T*(T+1))
 target=(desired+1/(lam+1))%1
 residue=nearint(target*Q)%Q
 j=(residue*pow(rstep.numerator,-1,Q))%Q
 j+=Q*1000000
 H=1+T*j
 zH=(H-1)*af-1/(lam+1)
 floor=zH.numerator//zH.denominator;theta=zH-floor
 kap0=T*floor;G0a=H-1;n0=-T*H-kap0;u0=(G0a-W*kap0)//T;m0=W*H-u0
 j0=nearint((F(H)-F(H-1,T)-(lam+1)*F(q1,G1))/(lam+1))
 gamma=(F(H)-(lam+1)*F(q1,G1)-(lam+1)*j0)*G1/(H-1)
 leads=[F(G1,T)]*(T-2)+[G1-gamma-F((T-2)*G1,T),gamma]
 S=lcm(*(x.denominator for x in leads))
 leads=[int(S*x) for x in leads]
 kap1,u1,n1,m1,G1,q1,D1=[S*x for x in (kap1,u1,n1,m1,G1,q1,D1)]
 k=T*D1*10**8
 offs=[1]*(T-1)+[H]
 dims=[l*k+o for l,o in zip(leads,offs)]
 A=dims[:-2]; b,c=dims[-2:];PA=prod(A);PR=prod(A[1:])
 ka=kap1*k+kap0;u=u1*k+u0;n=n1*k+n0;m=m1*k+m0
 p=m+n;d=W*p+m;e=ell*p+m;g=u+ka;q=ell*g+u;G=g+q;D=d+G;M=PA*b*c
 h,rem=divmod(M-e-q,D);r=d*h+e;s=n*u-m*ka
 checks={}
 def chk(name,ok): checks[name]=bool(ok)
 chk('literal G',G==sum(A)+b+c-T)
 chk('literal M',rem==0 and M==D*h+e+q)
 chk('actual floor rank',s==d*M-r*D and r==d*M//D and 0<s<D)
 chk('room affine formula',s==D1*theta*k-H*G0a and D==D1*k)
 chk('true lower augment capacity',s<=W*(m+n))
 chk('exact extraction',0<n<m and e+1<d and min(ka,u,n,m,h)>0)
 chk('uniform no repair',c%T==1)
 chk('near cube slopes',all(abs(F(x,u)-1)<=F(1,1000) for x in [d,*A,b,c]))
 B=(c-1)//T;G0=sum(x-1 for x in A)+b-1;g0=g-B;q0=q-(T-1)*B;c0=u-B
 chk('exact C0 decompositions',g0==G0-q0==c0+ka and c0==W*q0-ell*G0)
 C=ka+W+1;Zloc=2*C+3;vloc=Zloc*(1+2*W);Emax=Zloc*(1+2*ell)+2
 Gmax=f+5;Y=40000*Gmax+3;Vsize=u//10000
 RA=10*(Emax+Zloc*(1+T)+Y+C*(Y+3*T+3)+100)
 Bextra=3*C+2*Emax+10
 XA=A[0]-3-RA;XB=b-B-Vsize-Bextra
 FR=(Emax+vloc+C)*Gmax+2+C*(Y+2*T+3)+20
 FC=Emax+4*Zloc*T+4*(C+1)+2*Zloc+20
 M0=10*(1+Zloc*T+C*T+10*C*Gmax+C*(Y+2*T+3)+2*C+3*Emax+2*Zloc)
 H0=h+q0;s0=PA*b-H0
 chk('target rows fit',Y*Vsize>=q0 and Vsize>0)
 chk('vertical common P list fits',XA>=c0 and XB>0)
 chk('retained and complement force bounds',h>=2*FR*u and FC*u<=PA*b//8 and s0>=FC*u)
 chk('actual H0 fill',H0<=PA*b//3 and XA*PR*b-FC*u>=H0)
 chk('tail and path star margins',c0>=W+C and q0>=C and g0>=W+2 and G0-ell*g0>=W+2)
 low,num=divmod(h,B);high=low+(num>0)
 chk('physical preassigned and Hall',low>=2*M0 and h-M0*B-high>=PA)
 ssum=s0
 es=[]
 for hj,count in [(low,B-num),(low+1,num)]:
  if count==0:continue
  qo=hj-1
  sj=T*PA*b-(G0-1)*hj-T*h-(T-1)
  nres=3*PR*T*b-3*hj-(T-1)
  chk('neutral remainder '+str(hj),nres>=0 and sj-vloc*hj-nres>=0)
  ssum+=count*sj
  req=h-hj+ceil(F((vloc-1)*hj,T))
  rec={'hj':hj,'blocks':count,'sj':sj,'nres':nres,'required_aux_fibers':req}
  if f==1:
   qR=B-1;qN=qo-qR;au=XA-qo-2;bu=XB-qN
   chk('own matching '+str(hj),qR>=0 and qN>=3*Emax and qN<=XB and au>=0 and bu>=0)
   Ftile=(qo//2)*(qN//2)-min(qo//2,qN//2)+2*(qo//2)*(bu//2)+2*(au//2)*(qN//2)+4*(au//2)*(bu//2)
   chk('partial tile enough '+str(hj),Ftile>=req)
   rec.update(qR=qR,qN=qN,Aunused=au,Bunused=bu,Ftile=Ftile)
  else:
   Badm=XB+B-1;L=max([*A[1:],b]);K=ceil(F(qo,PR))+L-Badm
   Aown=ceil(F(f*K+1,T-1))+1;Aaux=XA-Aown
   Nsafe=PR*XB;Hbound=min(qo,Nsafe,K*(PR//A[1])*XB)
   Fgat=Aaux*max(0,Nsafe-ceil(F(Hbound+PR,2)))
   chk('actual roster and Aown '+str(hj),1<=K<=L and Aaux>=0 and PR*max(0,K-L+XB)>=3*Emax and qo>=3*Emax)
   chk('actual neighbor slice rank '+str(hj),(Aown-1)*(T-1)>=f*K+1)
   chk('selected-A aux enough '+str(hj),Fgat>=req)
   rec.update(Badm=Badm,L=L,K=K,Aown=Aown,Aaux=Aaux,Nsafe=Nsafe,Hbound=Hbound,Fgat=Fgat)
  es.append(rec)
 chk('original all S-label count',ssum==r)
 jt=min(s,W*m);pt=s-jt
 chk('actual q_new vertex counts',0<=jt<=W*m and 0<=pt<=W*n and m*ka+jt==n*u-pt)
 return {'f':f,'parameters':{'U':U,'theta':str(theta),'H':H,'scaling':S,'k':k,'leads':leads,'offsets':offs},'actual':{'dims':[d,*dims],'r':r,'s':s,'D':D,'u':u,'n':n,'m':m,'kappa':ka,'h':h,'h_j':[low,high],'B':B,'g0':g0,'q0':q0,'c0':c0,'P_A':PA,'P_R':PR},'local':{'C':C,'Zloc':Zloc,'vloc':vloc,'Emax':Emax,'Y':Y,'Vsize':Vsize,'R_A':RA,'Bextra':Bextra,'X_A':XA,'X_B':XB,'FR':FR,'FC':FC,'M0':M0,'H0':H0,'s0':s0,'sectors':es,'selected_prior':jt,'selected_spare':pt},'checks':checks}
out=[affine(f) for f in (1,2)]
for x in out:
 print('f=',x['f'],'true room fraction limit',x['parameters']['theta'],'checks',sum(x['checks'].values()),'/',len(x['checks']),'failed',[k for k,v in x['checks'].items() if not v])
print('--- RAW JSON ---')
print(json.dumps(out,ensure_ascii=False,sort_keys=True,indent=2))
assert all(all(x['checks'].values()) for x in out)
