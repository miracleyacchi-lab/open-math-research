# Arbitrary joint-zero nontermination, exterior return window, and intercolor repair bound
2026-12-15 JST. Continuation of joint-cross-budget (16d7ef5a8e316ed4df37c0a96403522cc75d62e1). For every number of open blocks in the cutoff B=2^X: no joint zero can be terminal (X>=6); quantitative first exterior label window, parity forcing a deficient color, and effective intercolor repetition constraint via degree-one Matveev. These are necessary conditions, not an unconditional bound on X or proof of H2.

## 1. Setup
Use the same actual assigned odd-a H2 forests, with isolated 3 and fixed 313->157->79 removed. Remaining ordinary rows p+1=2^h5^w prod children, h>=1,w>=0, all ordinary prime labels >=7 distinct and not 313; each child consumed only once. X is binary five-charge, Y=floor(log_2(5^X)), a>=Y, e>=X. Remaining binary h=a-Y-2,w=X; five h=Y-6,w=e-X-1. Let B=2^X. At a grouped joint zero f_2^*f_5^*=640/939 in the folded representation, r>=1 incomparable open blocks have q_j bottom, period x->M_j x-V_j, theta_j=U_j/G_j=V_j/(M_j-1) in (0,1] reduced, G_j odd, C_j=G_jq_j-U_j>0, k_j>=2 complete repetitions, actual top p_j=(C_j M_j^k_j+U_j)/G_j<=B. Restored and completed actual downward-closed cut has non-open root product A=A_2 A_5. Denote by D_i^0=2^H_i^0 5^W_i^0 the product of smooth rows of color i in the completed cut excluding the repeated rows of open blocks. Then
 f_i^* = A_i prod_{j in i} C_j / (D_i^0 prod_{j in i} G_j),
 939 A prod C_j=640 D_2^0 D_5^0 prod G_j,
 939 A | prod G_j < prod M_j, 
 M_j^k_j <= (B-1)/(q_j-1), G_j<M_j<B^(1/k_j).
No assumption of absence of cross-cancellation. Use T_j=U_j/(C_j M_j^k_j), P_i=prod_{j in i}(1+T_j), P=P_2 P_5, g=P-1. Actual completed cut f_in,i=f_i^* P_i; since these are inverse abundance products, f_in,i<=1 and P<=939/640. All omitted actual rows of both colors form F_out=prod(1+1/p), with E F_out=P, E=(1+2^-a)(1+5^-e).

## 2. Every joint zero has exterior, independent of r
Since C_j M_j^k_j=G_j p_j-U_j<G_j B<B^(3/2), and U_j>=1, every T_j>B^(-3/2). Hence g>B^(-3/2). As 2^Y>5^X/2, E-1<=6*5^-X. For X>=6, 25^X>576*8^X (base X=6 exact, ratio grows), so E-1<g/4. As g<=299/640<1/2, E<5/4, and
 F_out-1=(g-(E-1))/E > 3g/5 > g/2.
In particular no terminal zero exists for ANY number of opens at X>=6. The earlier r<=3, or r<=4 after expansion, terminal exclusion is superseded within this cutoff. This alone does not exclude a nonempty exterior.
For every omitted prime p, 1+1/p<=F_out<P=1+g, hence p>1/g.

## 3. First omitted prime in a quantitative return window
Let m=min omitted prime and c=r+omega(A) count actual completed cut roots. The nonempty omitted forest is covered by disjoint paths by choosing one omitted child at every omitted vertex that has one. A path starts either at a vertex consuming a cut root, at most c such starts by unique supply, or at a true leaf 2^h5^w-1>=m. Path labels grow at least by p_next>=2p-1; along a path starting p, abundance <=1+2/(p-1) (telescope the worst geometric growth), so log abundance <=2/(p-1). For all true leaf starts use 2/(2^h5^w-2)<=4/(2^h5^w), since m>=7. If t=floor(log_5 m), sum over w<=t, h>=1 with 2^h5^w>=m+1 is <=2/m for each w, and sum over w>t,h>=1 is <5/(4m). Distinct leaf labels allow summing over all these smooth values once. Thus
 log F_out <= 2c/(m-1)+(8(t+1)+5)/m
           <= (2c+8 log_5 m+13)/(m-1).
Also log F_out >= (F_out-1)/F_out > g/3, since F_out<P<3/2. Consequently
 g(m-1)<6c+24 log_5 m+39 <=6c+24 ln m+39.
Put u=gm. Obtain u<6c+40+24 ln(1/g)+24 ln u. For all u>0, 24 ln u-u/2<=24 ln48-24<100. Therefore
 1/g < m < [12c+280+48 ln(1/g)]/g.                        (R)
In particular using g>B^-1.5, ln(1/g)<1.5 X ln2, c<=r+sigma X, sigma=sum 1/k_j, the first omitted prime satisfies
 m < (12r+12 sigma X+280+72X) 2^(3X/2).
This does NOT bound all omitted primes or their charges. Each exterior row at m has w<=log_5(m+1), regardless of children. Previous cross-budget lower bounds apply separately to total omitted charge.

## 4. Exact parity obstruction and intercolor repair
rho_2=(3/4)*5^X/2^Y; rho_5=(313/160)*2^Y/5^X. Put u_i=rho_i f_i^*. Then u_2 u_5=1, and for actual cut, u_i P_i>=1+epsilon_i>1, epsilon_2=2^-a,epsilon_5=5^-e. Importantly,
 u_5=313 A_5 prod_{j in 5} C_j * 2^(Y-H_5^0-5) /
       [5^(X+W_5^0+1) prod_{j in 5} G_j].
H_5^0<=Y-6, and G_j odd; this is an even numerator over an odd denominator, so u_5!=1. Thus also u_2!=1. Let + denote the unique surplus color (u_+>1), - the other (u_-=1/u_+<1). The deficient color has at least one open block since P_->u_+. In general
 0<u_+-1<P_--1<=P_- sum_{j in -} T_j <2 sum_{j in -} T_j. (S)
Use positive-rational Matveev for u_+-1. Each u_i has form 2^b 5^v R_i with
 R_2=3 A_2 prod_{j in 2} C_j/prod_{j in 2} G_j,
 R_5=313 A_5 prod_{j in 5} C_j/prod_{j in 5} G_j,
 (b,v)_2=(-Y-H_2^0-2,X-W_2^0),
 (b,v)_5=(Y-H_5^0-5,-X-W_5^0-1).
The three rational bases are positive; if a base equals one or an exponent is zero it can be dropped. By actual cut abundance, D_in,i < rho_i A_i B^r_i <2 A_i B^r_i, where r_i counts opens in i. So H_i^0,W_i^0< (r_i+sigma)X+1, sigma<=r/2, and Y<3X, hence |b|,|v|,1 <= 8(r+1)(X+1)=B_exp. Let L=1+ln B_exp and
 H_i^*=1+ln g_i+ln A_i+sum_{j in i}(ln G_j+ln q_j), g_2=3,g_5=313.
R_i rational with numerator/denominator bounded using C_j<=G_j q_j; H_i^* bounds h(R_i), |ln R_i|, 0.16. For 2 and 5 take height parameters 1,2. The degree-one form of Matveev has constant 1.4*30^6*3^4.5*2<10^12. Thus, with C=10^12,
 u_+-1 > exp(-C L H_+^*).
Combining with (S) and T_j<=1/[(q_j-1)M_j^k_j], at least one deficient open j satisfies
 (q_j-1) M_j^k_j < 2 r_- exp(C L H_+^*).                  (I)
This applies to both colors and any r without additional assumptions on exterior or cross-cancellation. The controlling height is the OTHER color's rational state, not the full sizes 2^a,5^e.

## 5. Single-open and one-color zero representation refinements
If r=1 the open belongs to the deficient color and the surplus has NO opens. Hence R_+=g_+ A_+<=313 A<G<M with G=939A (in fact the inequality 939A<=G suffices). Matveev height of R_+ can be bounded by ln M, with no q dependence. Now H_+^0,W_+^0<X/2+1; the two exponents of the surplus have magnitudes <=4X+4. Also u_+-1<T (no factor 2 because exactly one open). Therefore
 k ln M+ln(q-1)< C (1+ln(4X+4)) ln M,
 k<C (1+ln(4X+4)).                                      (K)
This does not assert that the original representation has no one-open zero. Expanding all blocks with k <= ceil(C(1+ln(4X+4))) into their actual base rows prevents every one-open zero in the expanded representation, at the cost of X-dependent complexity inflation.

More generally suppose all open blocks lie in the same color. Then they all lie in the deficient color, and R_+=g_+ A_+<prod M_j. Use height sum_j ln M_j in place of H_+^*. Equation (I) yields some j in that color with
 k_j ln M_j < C L sum_j ln M_j+ln(2r).
Take b0>=1 original blocks in any representation, S0=sum_original ln M_j, L0=1+ln(8(b0+1)(X+1)). Expand every original block satisfying k_j ln M_j<=C L0 S0+ln(2b0) into actual base rows. Any surviving one-color zero would have r<=b0, sum_open ln M_j<=S0, hence contradiction. Every surviving zero therefore opens both colors. Complexity cost at most max(1,ceil([C L0 S0+ln(2b0)]/ln2)) times original K. Can do the general expansion instead: H0=1+S0+sum_original(ln G_j+ln q_j) bounds every H_i^*, since 939 A<prod_open M_j and g_i<=313. Expanding every original block with k_j ln M_j<=C L0 H0+ln(2b0) leaves NO grouped joint zero (apply (I) to any hypothetical new zero). The period widths and bottom q_j are those of original actual blocks, unchanged by expansion of other disjoint blocks. If b0=0 no zero initially. These are zero-free representation reductions at a nonuniform cost, not an absolute bound; applying prior peeling with expanded K can be far weaker than original separate Matveev peeling.

## 6. Scope, dependencies, source
No proof that the obligatory exterior cannot supply the transfer reserved by joint-cross-budget. No uniform bound on number/period widths/start heights of the open blocks, or on K, so no unconditional X,a,e upper bound. No Lean verification. Finite checker checks exact constants and finite synthetic rational controls only.
- Prior report: https://github.com/miracleyacchi-lab/open-math-research/tree/16d7ef5a8e316ed4df37c0a96403522cc75d62e1/Erdos1052/Reports/joint-cross-budget-20261215
- Tail path lemma: https://github.com/miracleyacchi-lab/open-math-research/tree/7264e8c54d3e2c998b88fe12455feb0592a23621/Erdos1052/Reports/joint-prefix-complexity-20261215
- Matveev theorem (positive-real multiplicative form, degree 1) as stated in Math. Commun. 30 (2025), 171-177, Theorem 2: https://hrcak.srce.hr/en/file/485505#page=2 and Czech Math. Bohemica theorem 2.1 https://mbpapers.math.cas.cz/full/151/1/mb151_1_3.pdf#page=3. Only theorem invoked; constants calculated here.
- Official assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
