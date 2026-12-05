from math import ceil
count=[0,0]; new=[0,0]; perfect=[0,0]; examples=[[],[]]; odd_new=[]; checked=0
for D in range(9,81):
 for e in range(D,81):
  for band in (0,1):
   if band==0 and D<12:continue
   S=D+e-2; eta=S-2+band; d=S+eta;s=D*e-d
   # Exact endpoint plateau: a must satisfy (s-1)(a+S)<a*De<=s(a+S).
   lo=max(e,(s-1)*S//(d+1)+1,(s+1)//2)
   hi=min(s*S//d,s-2,(D-1)*(e-1))
   for a in range(lo,hi+1):
    h=s-a;u=s-2*h;slack=s*(a+S)-a*D*e
    assert 0<=slack<a+S and h>=2 and u>=0
    assert s*eta<=h*d
    assert u*eta<=(2-band)*h
    assert min(s*eta,h*d)==h*(d-2)+band*h+min(u*eta,(2-band)*h)
    checked+=1;count[band]+=1;perfect[band]+=slack==0
    old=(u==0 or (band==0 and u*((eta+1)//2)<=h))
    if not old:
     new[band]+=1
     if len(examples[band])<8:examples[band].append((D,e,a,s,h,u,eta,slack))
     if band==0 and len(odd_new)<8:odd_new.append((D,e,a,s,h,u,eta,slack))
print('EXPECTED_RANK_BAND_COUNTS',count,'new_vs_previous_pair_conditions',new,'perfect',perfect,'checked',checked)
print('BAND_0_EXAMPLES',examples[0]);print('BAND_1_EXAMPLES',examples[1]);print('ODD_ROUNDING_EXAMPLES',odd_new)
