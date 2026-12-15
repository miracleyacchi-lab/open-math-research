from check import *
for M,K,d,L,h,k in [(10,10,3,4,1,[1,3,3,3]),(6,6,4,6,4,[1,1,1,1,1,1]),(11,10,3,4,1,[1,3,3,4]),(12,10,3,5,1,[1,3,3,3,2])]:
 ids,pairs,base,target,upper=flowplan(M,K,d,L,h,k);c=Counter(q for p,q,a,b in pairs);assert len(pairs)>0
 for s in range(10):
  rr=trial(M,K,d,L,h,68000+s,k);assert rr[0]==rr[2],rr
 print(M,K,d,L,h,k,'pairs',pairs,'maxclass',1+max(c.values()),'base',base,'target',target,'expected',upper,'PASS 10/10')
