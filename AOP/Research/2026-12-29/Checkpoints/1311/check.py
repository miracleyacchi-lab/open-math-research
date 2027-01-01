COMP=[];PART=[];REST=[]
print('N\tn\tm\te\tB\tdonor_increments\tpass\tfailed_guards')
for N in range(12,107):
 P=N**3;G=3*(N-1);c=N;S=G+c
 ok=[]
 for n in sorted({P*c//S,-(-P*c//S)}):
  m,e=divmod(P-n,G);B=n-m*c
  if e==0 or not 0<B<c:
   ss=()
   guards={'direct_core_independent':(-(-n//c))*(G+1)<=P}
  else:
   ss=(1,) if 2*e<=G else ((2,) if B>=2 else ())+((1,) if B%2 else ())
   assert ss
   guards={'ruling_dim':1<=e<=2*N-3,'stationarity':(m-1+G+e+2)*(G+1)<=P,
    'ruling_radials':all(m*(G+2)+e+s+1<=P for s in ss),
    'fresh':all(m*(G+2)+G+1+s<=P for s in ss),
    'ordinary':all((m+s)*(G+1)<=P for s in ss) and (m+1)*(G+1)<=P,
    'kernel_label':all(m+s-1>=s*G-e for s in ss),
    'free_label':all(n-2*m-s>=s*G-e for s in ss)}
  good=all(guards.values());ok.append(good)
  print(N,n,m,e,B,','.join(map(str,ss)),int(good),','.join(k for k,v in guards.items() if not v),sep='\t')
 (COMP if all(ok) else PART if any(ok) else REST).append(N)
print('complete',len(COMP),COMP);print('partial',len(PART),PART);print('unresolved_by_this_gate',len(REST),REST)
