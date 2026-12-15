# Exact integer certificates for the internal-donor theorem. No numerical rank assumptions.
PLANS={
 (9,16,40):[(4,[(8,10),(1,3)],4)],
 (10,11,35):[(4,[(9,11),(1,3)],2),(3,[(5,5),(5,5)],1)],
 (10,16,49):[(4,[(9,11),(1,2)],4)],
 (10,17,51):[(5,[(5,8),(5,8)],1),(4,[(9,11),(1,2)],3)],
 (11,11,46):[(6,[(10,14),(1,6)],1),(5,[(6,8),(5,8)],1)],
 (11,12,44):[(4,[(10,12),(1,2)],3)],
 (11,13,47):[(5,[(6,9),(5,8)],1),(4,[(10,12),(1,2)],2)],
 (11,13,54):[(7,[(10,15),(1,7)],1),(6,[(9,13),(2,6)],1)],
 (11,14,51):[(5,[(6,9),(5,8)],2),(4,[(9,11),(2,2)],1)],
 (11,15,53):[(5,[(6,9),(5,8)],3)],
 (11,16,53):[(4,[(10,12),(1,2)],4)],
 (11,18,66):[(6,[(9,13),(2,6)],3)],
 (12,12,48):[(4,[(11,13),(1,2)],3)],
 (12,12,57):[(6,[(10,14),(2,6)],2)],
}
def verify(a,b,c,plan):
 assert 4<=a<=b<c<(a-1)*(b-1)
 L=a+b-2; r=(a*b*c+L+c-1)//(L+c); E=a*b-r
 assert sum(B*k for B,cs,k in plan)==b
 assert sum(sum(e for s,e in cs)*k for B,cs,k in plan)==E
 for B,cs,k in plan:
  assert sum(s for s,e in cs)==a
  assert all(0<=e<=min(s*B,B+max(0,s-2)) for s,e in cs)
  n=a*B-sum(e for s,e in cs); M=r-n;assert M>=0
  rows=[]
  for s,e in cs:
   ni=s*B-e; Q=max(0,c-ni);v=n-ni
   for u in range(s):
    d=e//s+(u<e%s)
    if d:rows.append((d,max(0,Q-v//d),Q,v))
  assert all(t<=min(Q,M) for d,t,Q,v in rows)
  loads=[0]*M
  for d in range(B,0,-1):
   order=sorted(range(M),key=lambda l:loads[l]); p=0
   for w,t,Q,v in rows:
    if w!=d:continue
    J=[order[(p+j)%M] for j in range(t)];p+=t
    assert len(set(J))==t and d*(Q-t)<=v
    for l in J:loads[l]+=d
  assert all(w<=B for w in loads)
 return r,E,r*L-c*E
if __name__=='__main__':
 for abc,plan in PLANS.items():print(abc,verify(*abc,plan),'PASS')
 print(len(PLANS),'exact packing certificates verified')
# Local execution: all 14 PASS. (12,12,57) has slack 8. None of these
# certificates uses a finite-field rank assumption. See PROOF.md.
