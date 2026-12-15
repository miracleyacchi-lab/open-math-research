# G71: effective near-diagonal sector with distributed integer corrections

**M.** Every strict admissible long-third format 5<=a<=b<c<(a-1)(b-1), t=c-(a+b-2)>=1, with b>=200a(a+t), has full actual critical tangent rank and the official integer-grid witness. No parity/divisibility gate. This is a sufficient sector, not unrestricted H3. It improves G70's effective small-axis sector; the archived large-axis sector still gives a different stronger gate in part of the domain.

**Inputs.** At pinned main c069511981b6d07b9545068d843f1fb0402af816, use all-large-first-axes/SECTOR.md §§1–3 (the genuine packet rank theorem, not its special allocation), exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (four-consecutive owners), and G70's exact budget identity. The two nonadjacent equal-size donor pairs are credited to fixed-axis-and-finite-exception-reduction/NEAR_DIAGONAL_ANY_AXIS.md; the new quantitative correction distributes balancing over all jointly accessible receivers, and the improved weighted Hall test uses the precise forbidden graph.

## 1. Offsets and all allowed-edge gates

Put L=a+b-2, R=ceil(abc/(L+c)), m=floor(R/a), h=R-am, D=2m-b, y=t-2D, sigma=RL-c(ab-R). If t<=200, then 2b>=400a(a+t)>(at-1)(2a-4+t); the four-owner theorem applies. Also if R=ceil(a(2b+t)/4), the second four-owner criterion b>=3t+8 applies. Hence take t>=201 and R< a(2b+t)/4: the strict inequality follows from the exact critical formula and the previous excluded ceiling equality. Thus y>4h/a.

The exact critical formula yields m>=b/2-1>=b/3, D<=t/2 and D>bt/(2L+t)-2. Since 2L+t<=2b+2(a+t)<=2.002b<2.01b and t>=201, D>98, hence D>=99. Also a+t<=b/(200a)<=b/1000.

Choose cyclic integral offsets u_i with |u_i|<=2, sum u_i=h, and write s_i=u_i+u_{i+1}. We require s_0=s_2=k, s_1=s_3=k+1 for some k in {-1,0,1}, and s_i+s_j<=a+y-4 for i!=j. For a>=9 choose k=0 if h<=a-3, k=1 otherwise. Start with (0,k,1,k-1,2), and fill the remaining a-5 slots by elements of [-1,1] summing to h-2-2k. This is possible by the indicated bounds on h. Only s_4 can exceed two, and it is at most three. Every pair of distinct sums is at most five, and a+y-4>=6. For 5<=a<=8 use the 26 explicit offset patterns, checked by the exact certificate script; their allowed-edge gate holds already at the minimum y=floor(4h/a)+1.

Take M_i=m+u_i, K_i=b-M_i, d_i=D+s_i, ell_g=c-M_g-M_(g-1)=t-D+a-2-s_(g-1), full receiver i+1 and partial edges g not in {i,i+1}. All M_i are positive and less than b, M_i>=K_g, 1<=d_i<=K_g-2 (since K_g>=b/2-t/4-3 and d_i<=t/2+4). On an allowed edge i!=g-1, hence ell_g-d_i=a+y-2-s_i-s_(g-1)>=2. In particular 0<ell_g<=t+a+4.

## 2. A positive fractional transport with a constant D threshold

Let S_i=M_i d_i, x_g=K_g ell_g-(R-M_g-M_(g-1)); add sigma to one x_g to define X_g. Direct expansion gives sum S_i=sum X_g. For mu=R/a, kappa=b-mu, delta=2mu-b, tau=c-2mu, Delta_i=M_i-mu, the exact demand formula from G70 is
  x_g=mu delta-sigma/a-Delta_g tau-(kappa-1-Delta_g)(Delta_g+Delta_(g-1)).
The assumptions imply 0<tau<=a+t<=b/1000, |Delta_i|<=3, sigma<2L+t<=2.002b<5m, 0<=mu delta-Dm<=2m+D+2<3m, |kappa-1-Delta_g|<=m+5, and m>=b/2-1>=100000. Thus |X_g-Dm|<20m: the five contributions are bounded by 3m, m, .009m, 7m and 5m. Direct expansion gives |S_i-Dm|<=4m+2D+8<20m. In particular all margins belong to [(1-.21)Dm,(1+.21)Dm] since D>=99.

On the bipartite allowed graph place baseline Dm/[4(a-2)] per edge. Subtract the baseline. Residual margins on both sides lie between .54Dm and .96Dm. Hall's weighted inequalities follow with no a-dependent relative error: a single donor sees a-2>=3 receivers; two distinct donors see at least a-1>=4 receivers; any set of at least three donors sees every receiver (each receiver forbids exactly two donors). For the first two cases use 3*.54>.96 and 4*.54>2*.96. For the third use nonnegativity and equality of the total margins. The transportation max-flow theorem gives the residual real flow, hence positive weighted f_ig after restoration. Divide row i by d_i to get p*_ig>=m/[5(a-2)], since D>=16 and d_i<=D+4.

Round each row individually to floors and ceilings preserving its integer sum M_i. Let e_g=X_g-sum_i d_i p_ig. Then e_g is integral, sum e_g=0, |e_g|<=a(D+4).

## 3. Two packet sizes, distributed balancing

Put d=D+k, with donors 0,2 of weight d and 1,3 of weight d+1. Solve
  d v_g+(d+1)w_g=e_g,   sum v_g=sum w_g=0.
Take w_g as the least nonnegative residue mod d and subtract d from as many distinct entries as needed to make the sum zero (the sum is divisible by d and less than ad). Define v_g by the equation. Thus |w_g|<=d and |v_g|<=a(D+4)/(D-1)+D+2<=2a+D+2. Let Z=2a+D+2.

**Distributed balancing lemma.** For two donors whose forbidden pairs are disjoint, any integral signed receiver changes z_g of total zero and |z_g|<=Z can be realized with row-preserving changes on allowed edges of magnitude at most 3Z+2. The two receivers accessible only to donor 1 and the two accessible only to donor 2 have their prescribed changes forced on them. On the remaining C=a-4>=1 receivers give donor 1 floor(z_g/2) and donor 2 the remainder. The row-1 imbalance S has |S|<=2Z+C/2 by sum_g z_g=0. Distribute correction -S across the C shared receivers in floor/ceiling nearly equal amounts, simultaneously making the opposite changes to donor 2. Each shared entry changes by at most (Z/2+.5)+(|S|/C+1)<=2.5Z+2<=3Z+2. Forced entries are bounded by Z. Both rows now sum to zero and the required signed receiver changes hold exactly.

Apply this lemma to v_g using donors 0,2, and w_g using donors 1,3. Their forbidden pairs are disjoint within each pair and the two pairs consist of different donors. Every resulting integer p_ig is at least
  m/[5(a-2)]-1-(3Z+2)
    >= b/(15a)-6a-3D-9
    >= b/(30a)
    >= 3(t+a+4)
    >= 3ell_g.
For the penultimate numerical estimates use b/(30a)>=(20/3)(a+t), D<=t/2, t>=201. Thus no negative counts or tiny positive packets arise. The exact weighted target equations hold, giving the rank criterion of SECTOR §§1–3 with its genuine local-to-global realization. The nonzero integer full minor has degree <=2abc, hence a point on the official integer grid exists by coordinatewise interpolation. No finite rank tests are used.

The result uses G70's budget algebra but does not use its D>=10000a or spanning-tree error bound. Remaining formats outside this or other archived gates are not asserted solved.