# Logarithmic packing of near-tight ancestor thresholds
2026-12-12 JST. M/C/O. Both e parities and sibling 8|e included. Original H2 and four children open at the live parent page. Previous interrupted periodic-ancestor-dispersion result was already published. Its proof and checker reread; its small-cofactor witness is inherited. This is a compact repository transcription of the expanded local proof (Git blob c5383bc01e17b24a3ef0826c3dd849f405364def, SHA256 63a98bc7060e58cddaf76f549c713de7a7157f8966a3e4b965e5a01597b58dac). No archive-wide independent reproof or world-priority claim.

## Setup and inherited witness
For a UPN write x_p=p^f_p and prod(x_p+1)=2 prod x_p. Choose hubs S containing 2 and every odd base with split supply, optionally others; |S|<=m. Nonhubs are distinct odd prime-power labels, supplied uniquely and completely, forming forests D_b from b^N+1 for b in S, N=f_b. Row x+1=M_x prod children with M_x even S-smooth. Child labels decrease and each child has only one supplier. Set h_x=v_b(x+1), d_x=(x+1)/b^h_x, B_t={x:h_x>=t}, A_t=B_t union its ancestors, H=sum heights, rho=N-H(D_b), r_t=N-H(A_t). Then r_t=rho+sum_(D_b minus A_t)h_x. By global valuation balance rho>=0, except possibly b=2,S={2} when rho>=-1. Let eps=1 only in the latter case, 0 otherwise. In single-five E, rho=Y for b2 and X for b5, both nonnegative. Near-tight means t>=2, B_t nonempty, r_t<=t+s for integer s>=1.

From periodic-ancestor-dispersion-20261212: for every near-tight threshold a witness x exists with t<=h_x<t+L and d_x<=D, where L=s+m+6 and D=(64*16*4^m*b^s)^2=2^(20+4m)b^(2s). Brief rederivation: sum 1/x<1; disjoint increasing leaf-start paths and smooth leaf Euler product yield sum(x-1)^(-1/2)<8*4^m. For R_t=sum_(B_t)b^t/(x+1), distinct-child injection and smooth leaf pairs give R_t<=A=1+2^m; height tail <=A*b^-L and d>D tail <=C/sqrt(D), C=16*4^m. Q=b^N+1, QF(A_t) integer divisible by b^H(A_t) via cancellation. If H<=N, b^t(1-1/F(A_t)) >= (b^t-1)/(b^r_t+1); if H>N, left side>=b^t/4. Upward path product <(x+1)/(x-1) gives left side <2R_t. If no witness, R_t<=3*b^-s/64; near-tight lower bound>=3*b^-s/5 (or >=1 if overspent), contradiction.

## New logarithmic packing
Let t0=2s+22+4m, so b^t0>D+1. In [t0,T] greedily select smallest uncovered near-tight thresholds t_1<...<t_k, each covering [t_i,t_i+L-1]. Choose respective witnesses x_i. Every proper descendant of x_i has label <=d_(x_i)<=D because its children divide d_(x_i), and later descendants decrease. Thus its own height is <t0. For i<j, h_(x_i)<t_j by separation, and no proper descendant has height>=t_j either. Hence x_i is outside A_(t_j), and witnesses are distinct. Exact residual identity gives
  r_(t_j)>=rho+sum_(i<j)h_(x_i)>=rho+sum_(i<j)t_i.
Near-tightness implies sum_(i<j)t_i<=t_j+s+eps. Put S_j=sum_(i<=j)t_i,z=s+eps; then S_j-z>=2(S_(j-1)-z). For k>=2, 2^(k-2)(t0-z)<=S_(k-1)-z<=t_k<=T. For k<=1 the resulting bound is trivial when T>=t0. Early thresholds count<=t0-2; each selected representative covers <=L. Thus
  C_s(T)<=t0-2+L*(2+floor(log2(T/(t0-s-eps)))) (T>=t0);
  C_s(T)<=max(0,T-1) otherwise.
No cap on leaves, branch count, depth, root count, labels, source exponents or transfer. Single-five m=2,eps=0,b=2 or5:
  C_s(T)<=2s+28+(s+8)*(2+floor(log2(T/(s+30)))).
The known rho term can sharpen the recurrence. This improves the previous count O_s(T/log T) at fixed e to O_s(log T), with no fixed-e premise.

## New macroscopic and integrated dispersion
Uniformly at fixed m, T<=max h -> infinity, for any s=s(T)>=1 with s=o(T), C_s(T)/T->0. If s=floor(delta*T), 0<delta<1/2, limsup C_s(T)/T<=delta*(4+log2(1/delta)); at delta=1/16 this is 1/2. At least (1/2-o(1))T thresholds therefore have r_t>t+floor(T/16). For single-five r_t>=0, the inherited lower bound with R_t<=5 gives b^t-1<10(b^r_t+1)<=20*b^r_t, hence r_t>=t-4. Thus
  sum_(t=2)^T(r_t-t)>=(T-1-C_s(T))*(s+1)-4*C_s(T);
  liminf T^-2 sum r_t>=17/32.
Writing mu_x=max own height over descendants including x itself, exact double count gives
  sum_(t=2)^T r_t=(T-1)rho+sum_x h_x max(0,T-max(1,mu_x)).
Retain rho unless rho=o(T); fixed e on binary side suffices. No universal a,e,L,K or max-height bound. Fixed-e escape with bounded max h instead has bounded leaves and unbounded internal exceptions by merged R2. Geometrically spaced relaxed singleton heights can attain logarithmic packing; not actual UPNs. No general fixed-e finiteness or official closure.

## Actual verification and provenance
Local full Python checker SHA256 3a5939209fc390fc1179752fac83a802df42c51f6911d5830e798006ec7cd1b7, Git blob 67b9fbebe8ac203a905963b23f8449785d7f220d, executed twice with byte-identical output (check.log). Full source and expanded proof retained as conversation files. 5 known UPNs,75 hub profiles,255 source instances,390 actual count checks; known UPNs have no t>=t0 representative. Synthetic integer forests 360,2160 count checks,982 separated outside pairs; geometric profiles 12,1112 outside pairs,max packing9; independent abstract profiles 1466. Synthetic cases without witness explicitly skipped, not actual E or proof by sampling. Compact replay.mjs is separate and was run twice in V8 with identical results. No Lean/kernel/official checker or submission, no lease change, comprehensive archive/tree/priority audit incomplete. Live assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; root https://www.erdosproblems.com/1052 remains open. Earlier Hancl-Kolouch product irrationality theorem requires rapid growth not proved here and is not used.
