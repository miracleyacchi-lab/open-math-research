from verify import cd,plan
eligible=extra=widths=perfect=0
examples=[]
for d in range(4,100):
 s=d+1;N=s*d*d
 for K in range(2,d//2+1):
  b,R=divmod(d*d-K,2*K);m=cd(N,K)-d;t=2*s*b-(m-d)
  if not (0<=t<=2*s and b-(t>0)>=s and R+2*K*(t>0)<=d-1):continue
  _,bs,es=plan(d,K);eligible+=1
  assert sum(es)==2*K*(d-1)-2*(K*(m+d)-N)
  hi=cd(N,K-1)-d-1
  old=d+(2*s-2)*max(s,cd(d*d-K,2*K))+max(s,cd(d*d-K*K,2*K))+max(s,cd((d-K)**2,2*K))
  if old>m:
   extra+=1;widths+=min(old,hi+1)-m
   if N%K==0:perfect+=1
   if len(examples)<12:examples.append((2*s,K,m,hi,old,t,R))
print('d=4..99 K=2..floor(d/2)')
print('whole plateaus',eligible,'new relative to Theorem B',extra,'extra formats',widths,'exact first widths among new',perfect)
for a,K,m,hi,old,t,R in examples:print(a,K,m,hi,old,t,R)
