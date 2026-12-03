from transfer import *
import previous_criteria as old
fan=old
count=cert=new=perfect=nondiv=0;examples=[];newcases=[];relaycases=[]
for a in range(4,21):
 for b in range(a,41):
  for c in range(b,min(100,(a-1)*(b-1))+1):
   r=ceildiv(a*b*c,a+b+c-2);count+=1
   os=[(a,b,c),(a,c,b),(b,c,a)]
   opts=[(o,allocation(*o,r)) for o in os]
   opts=[(o,w) for o,w in opts if w is not None]
   if not opts:continue
   cert+=1
   perfect+=r*(a+b+c-2)==a*b*c
   nondiv+=all(r%x for x in (a,b,c))
   prev=old.best(a,b,c,r)==0 or any(fan.fan1(*o,r) or fan.fanperfect(*o,r) for o in os)
   if not prev:
    new+=1;newcases.append((a*b*c,a,b,c,r,opts[0][0],opts[0][1][2]))
   for o,w in opts:
    if w[2]['relay_max']>0:relaycases.append((a*b*c,a,b,c,r,o,w[2]));break
print('FORMATS',count,'CERTIFIED_RELAY',cert,'PERFECT',perfect,'NON_DIVISIBLE_ANY_AXIS',nondiv,'OUTSIDE_F046_THREE_CRITERIA',new)
print('SMALL_NEW',sorted(newcases)[:12]);print('SMALL_POSITIVE_RELAY',sorted(relaycases)[:12])
# Exhaustive exact hierarchical split checks: all compositions for m<=20.
checks=0
for m in range(2,21):
 M=m*(m-1)//2
 for q in range(M+1):
  t=tree2(list(range(m)),{0:q,1:M-q});labs,ed=edges(t)
  assert sorted(labs)==list(range(m)) and len(ed)==M and len({tuple(sorted((i,j))) for i,j,h in ed})==M
  assert sum(h==0 for i,j,h in ed)==q
  checks+=1
 if 5<=m<=14:
  for x in range(M+1):
   for y in range(M-x+1):
    t=tree3(list(range(m)),{0:x,1:y,2:M-x-y});labs,ed=edges(t)
    assert sorted(labs)==list(range(m)) and len(ed)==M and len({tuple(sorted((i,j))) for i,j,h in ed})==M
    assert [sum(h==v for i,j,h in ed) for v in range(3)]==[x,y,M-x-y]
    checks+=1
print('TREE_PARTITION_CHECKS',checks)
fc=0
for K in range(2,16):
 for j in range(1,K):
  for m in (4*K+5,4*K+6,5*K+12):
   a,b,c,r=family(K,j,m);assert allocation(a,b,c,r,False);fc+=1
print('ARBITRARY_RATIONAL_FAMILY_CHECKS',fc)
