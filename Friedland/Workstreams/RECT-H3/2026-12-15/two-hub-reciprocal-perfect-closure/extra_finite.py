"""Extra divisibility branch: exact normalized tests up to specified block size."""
from finite import blocktypes,ranktest
from extra import finite
import sys
cap=int(sys.argv[1]) if len(sys.argv)>1 else 15000
total=0;shapes=0;defer=[]
for v,j,z in finite():
 a,b,c,R,E,Y,d,delta,mm,mx,K,Kmax=z
 if v*E>cap:
  defer.append((a,b,c,v,E*v));continue
 if (v*j-15)%5==0:continue # already in finite.log
 if (v,j) not in {(7,4),(7,6),(7,7),(12,2),(12,3),(12,4),(17,2)}:continue # other exceptions use analytic/pinned results
 shapes+=1
 for i,M in enumerate(blocktypes(2,v-1,c)):
  for trial in range(3):
   seed=57100000+10000*v+100*j+10*i+trial
   res=ranktest(a,b,v-1,M,seed)
   if res:
    assert sum(res)==E*v
    print('PASS extra',a,b,c,'v,j',v,j,'M',M,'seed',seed,'B,ord,deriv',res,'total',E*v,flush=True);total+=1;break
  else:raise AssertionError((a,b,c,M))
print('PASS',shapes,'extra shapes',total,'block types; deferred',defer,flush=True)
