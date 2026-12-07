from scan import cd,expected,previous,parameters,plan

def profile(T):
 if T==0:return (0,0)
 if T in (2,3):return (0,T)
 if T>=4:return (T//2,T-T//2)
 return None

def good(h,e,W,K,c,T,k):
 bs=profile(T)
 if bs is None:return False
 A=max(0,h*h-K-e*(W-T));R0,R1=[max(0,A-c*b) for b in bs];C=k*(2*h-k-1);D=k*(k-1)
 return max(0,R0+R1-min(A,C))<=min(D,R0,R1) and max(R0,R1)<=min(A,C)

def minwidth(h,e,W,K,c,k):
 for T in (0,2,3):
  if T<=W and good(h,e,W,K,c,T,k):return T
 if c<=2*e:return None
 best=None
 for par in (0,1):
  lo=2;hi=(W-par)//2
  if hi<lo or not good(h,e,W,K,c,2*hi+par,k):continue
  while lo<hi:
   mid=(lo+hi)//2
   if good(h,e,W,K,c,2*mid+par,k):hi=mid
   else:lo=mid+1
  T=2*lo+par;best=T if best is None else min(T,best)
 return best

def route(d,m):
 s,r,h,K,W,e=parameters(d,m)
 if not(1<=K<=h<=d and W>=2):return None
 c=min(d,2*(e+K));T0=minwidth(h,e,W,K,c,0);T1=minwidth(h,e,W,K,c,1)
 if T0 is None or T1 is None:return None
 rem=W-(s-K)*T0-K*T1
 if rem<0:return None
 if rem==1 and not (good(h,e,W,K,c,T0+1,0) or good(h,e,W,K,c,T1+1,1)):return None
 return (h,K,W,e,c,T0,T1,rem)

if __name__=='__main__':
 counts={'total':0,'previous_new':0,'routing':0,'union':0,'extra':0};ex=[];best=[]
 for d in range(4,61):
  for m in range(2*d+2,previous(d)):
   p=plan(d,m);q=route(d,m);counts['total']+=1;counts['previous_new']+=p is not None;counts['routing']+=q is not None;counts['union']+=p is not None or q is not None;counts['extra']+=p is None and q is not None
   if p is None and q is not None:
    if len(ex)<16:ex.append((2*d+2,m,q))
    if m<4*(d+1):best.append((m/(2*d+2),2*d+2,m,q))
 print('d4..60',counts)
 print('first additional',ex)
 print('lowest width ratio m/a among extra',sorted(best)[:12])
