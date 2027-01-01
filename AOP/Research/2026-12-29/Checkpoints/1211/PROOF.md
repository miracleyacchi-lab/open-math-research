# Ordinary nonperfect Farey Slab consumer for arbitrary rational density >1

2027-01-01 JST. Generalizes low-density actual Farey consumer to ANY integer baseline D>=1 and noninteger rational slope, plus integer perfect slopes. Uses actual all-density marked theorem (basic larger threshold, not relying on tighter pending improvement). Gives explicit all-rank sorted ordinary families for every rational density >1, including genuinely nonperfect widths and unbounded reduced denominators, with core-size threshold. No general prescribed aspects/completeness claim. Independent math audit requested, no finite seeds or enumeration.

Dependencies: actual dual-cluster all-density perfect coefficient base /tmp/aop-arbitrary-all-density-dual-cluster-perfect-base-20270101.y4lQlr/PROOF.md SHA 520df9b55f5212dadae7f98dd654aecbc4cdc650135fb71078fc3e2fccb2b09c and actual nonperfect vector strip extension /tmp/aop-vector-gale-product-polynomial-nonperfect-strip-extension-20270101.Ap7rO3/PROOF.md SHA 5e7b45df65c3aae54f757f43e45905f74e42547c3b4f7d1da2f9dacdf0649845. Thus for any h>=2,t=h+j>h, actual marked (h,A,B;t;u,0,0) expected rank ALL u whenever A>=t,B>=N_h,t=(h-1)(t-1)+1 (or swap): choose k0=t-1 in source base, N=k0 h-t+2 equals stated threshold, then arbitrary free strips extension. Stronger near-minimal threshold source separate and may further improve. Farey basic physical consumer proof /tmp/aop-ordinary-nonperfect-low-density-farey-slab-consumer-20270101.w2PhbM/PROOF.md SHA 313da322db50b271a2fcc41f419ca2263c7057c625d8b71563318f0b3d45339c, exact Farey adjacencies and common rank opens consumed.

## 1. Exact same-sign general integer baseline dispatcher

Fix ordinary core A,B, distinguished split C, L=A+B-2, literal rank r, integer D>=1. Put
   rho=(r-D C)/C, delta=(AB-r-D L)/L.
Assume 0<rho,delta<1 (density between D and D+1 in both slopes). Global raw room ABC-r(L+C)=C L(delta-rho). Choose Farey order Q. Two adjacent fractions a1/b1<=rho<=a2/b2 (or exact equality) give exact nonnegative integer decomposition (C,r-D C)=n1 (b1,a1)+n2 (b2,a2), via det(a2 b1-a1 b2)=1, n1=a2 C-b2(r-DC), n2=b1(r-DC)-a1 C. Drop zero groups. For equality, ratio reduced implies integer multiples. Split actual C-axis into widths h=b_i, each owns t_i=D b_i+a_i ordinary labels, exterior u_i=r-t_i true corresponding radial fibers. Raw slot count b_i r+t_i L and signed room L(b_i delta-a_i). Thus lower succeeds if all used fractions<=delta and local actual raw independent; upper all>=delta and local actual full. Each used interior 0<a_i<b_i gives h=b_i>=2,t_i>h, exact local expected from dependency if
   A>=t_i,
   B>=(b_i-1)(t_i-1)+1
(or swap). This is actual all-u at that literal u_i, not assumed perfect. All slab desired rank opens pull back nonempty to same supported physical mark space (own first vector supported in its slab, all actual core pairs freely variable), finite common intersection, direct sum by slab of actual terms, as prior proof. Hence true ordinary target at literal r. At critical floor/ceil independently, both yield all ordinary by remove/append.

Endpoint 0/1 has singleton h=1,t=D ordinary matrix tangents. If A,B>=D, exact actual ordinary matrix span at D is D(A+B-D)=D(L+2-D), add r-D genuine radial pure labels until full; rank min(AB,r+D L-D(D-1)). For lower same-sign and D>=2, raw rank defect D(D-1)>0, cannot use. For D=1 actual exact lower. Endpoint 1/1 has singleton t=D+1 (A,B>=D+1), rank min(AB,r+(D+1)L-D(D+1)); upper full ONLY if delta<=1-D(D+1)/L. No assumption integer endpoint expected rank. General families below avoid BOTH endpoints, thus no hidden defect.

## 2. Interior central fraction, explicit nonperfect family already at A=t

Let D>=1, b>=2, 0<a<b, gcd(a,b)=1. Central true density ell*=AB/(L+C)=D+a/b=t/b with t=D b+a. First consider 1<a<b-1, so central's immediate neighbors in Farey order Q=b are both interior. Their denominators b_i<b and numerators a_i<=a (det adjacencies a b_prev-a_prev b=1 or a_next b-a b_next=1). Then t_i=D b_i+a_i<=D b+a=t, and all local thresholds (b_i-1)(t_i-1)+1 <= (b-1)(t-1)+1.

If r*=C ell* noninteger f=r*−floor(r*)∈(0,1), at lower and upper literal counts:
   rho_- = a/b - f/C, delta_- = a/b + f/L;
   rho_+ = a/b + (1-f)/C, delta_+ = a/b - (1-f)/L.
For perfect f=0 both rho,delta=a/b at r=r*. If C>=b²,L>=b, all literal rho,delta in (0,1) by shifts<1/b. Farey neighbor gaps from central are 1/(b b_i)>1/b² (neighbors denominator<b). Therefore lower rho bracket uses predecessor+central, upper central+successor (or central only at perfect), and each pair automatically correct sign because central lies between rho and delta. If A>=t,B>=(b-1)(t-1)+1 and C>=b²,L>=b, all actual local bounds hold. Thus all ordinary ranks expected, regardless b|C. This is genuine NONPERFECT when b does not divide C.

Explicit sorted infinite family choose A=t=D b+a, ANY integer B>=b t,
   C=(b-1)B-A+2.
Then L+C=b B, true ell*=A B/(b B)=t/b exactly. A<=B<=C (b>=3 here; b≥2 but interior a implies b>=4), C>=b²,L>=b via bound. Exact above proof. Nonperfect whenever B+a-2 not divisible b (C mod b=-(B+a-2)). Infinite such B. Arbitrary rational D+a/b, arbitrary reduced denominator b, and arbitrary min A via t. No prior external novelty assumed.

## 3. All endpoint central fractions avoided via slightly larger A and Q=b+1

For all 0<a<b (including a=1,a=b-1,b=2), choose Farey order Q=b+1. Central a/b remains included, and BOTH immediate neighbors are INTERIOR: 1/Q<a/b<1-1/Q as a≥1 and a≤b-1. All three used fractions have h=b_i<=Q, 1<=a_i<=b_i-1. Hence t_i=D b_i+a_i<=T=(D+1)Q-1; actual local threshold N_i=(b_i-1)(t_i-1)+1<= (Q-1)(T-1)+1.
Require central actual density D+a/b as above, A>=T,B>=(Q-1)(T-1)+1, C>=Q²,L>=b. True lower/upper shifts same formulas. Adjacent Farey gaps from central 1/(b b_i)>=1/(b Q)>1/Q² (Q>b). Thus at r± each bracket is immediate neighbor+central, no crossing, correct sign. All used fractions interior, no singleton defect. This proves all ordinary ranks including endpoint central fractions under stated actual bounds.

Explicit all-rational noninteger family choose A=2t=2(D b+a) and ANY integer B>=Q T, set
   C=(2b-1)B-A+2.
Now L+C=2b B, so ell*=A B/(2b B)=t/b exactly. Also A>=T: using a>=1, difference A-T=(D-1)b+2a-D>=0 for D>=1,b>=2 (D=1 gives 2a-1>0). B>=A from Q T>=D Q²+Q and A<=2(D+1)b-2, difference positive D b²+D-b+3. B>=local threshold; C>=(2b-2)B+2>=Q² since B>=Q T,T>=Q,b>=2, and sorted A<=B<=C. L>=b. Thus all stated conditions automatic. Nonperfect whenever b does not divide C, equivalently B+2a-2 not divisible b; infinitely many B. This handles every rational density >1 but not integer, arbitrary D and b, with explicit though nonoptimal core threshold. No endpoint matrix singleton falsely assumed.
If using smaller A, actual dispatcher with interior neighbors can work whenever bounds explicitly checked; source gives only these sufficient families.

## 4. Integer central density D>=2 (always perfect)

If ell*=D integer>=2, r*=DC integer. Suppose C>=2, A>=3D, B>=6D-1 (or swap). Express C as sum of widths2 and3 (even C all 2, odd C>=3 one3 plus 2). Each slab h∈{2,3}, owns t=D h>h. Actual local threshold h2 gives N=(2-1)(2D-1)+1=2D, h3 gives N=2(3D-1)+1=6D-1; own populations<=3D. Exterior aux r*-t. Since AB=D(L+C), AB-r*=D L, each slab raw room h D L -t L=0. True marked exact gives full each, common actual supported opens, parent full at perfect rank, all ordinary by remove/append. D=1 not invoked because t=h outside all-density base; available earlier independent-first-vector/normal-frame schemes separate. Example sorted D>=2,A=3D,B>=6D-1,C=2B-3D+2 yields exact ell*=D. No singleton width1 density D defect.

All ordinary results conditional on exact actual all-density marked dependency and nonperfect extension, independently reviewed as appropriate. No generic mixed-sign assertion, no closure of entire density slice for smaller A/B, no finite sweep, no Lean. Independent audit requested of general baseline actual local count, endpoint defect, Farey central shift inequalities, explicit arbitrary D nonperfect families, and integer 2/3 split.
