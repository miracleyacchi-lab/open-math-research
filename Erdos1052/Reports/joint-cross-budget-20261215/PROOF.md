# Color-wise residual transfer budget at an arbitrary joint exact-zero state
2026-12-15 JST. Continuation of joint-zero-frontier (8974f33e4c15d186acf79a3a0a2c81417a7be6d8). New all-size lower bounds on REMAINING binary five-charge and five-source dyadic height at every joint zero, for any number of independent or cross-cancelling open repeated blocks. Exclude complete exterior for <=3 opens, extend to <=4 after finite expansion, and exclude modal exterior in many multi-open regimes. No assumptions on omitted prime sizes, shape, or number; not unrestricted H2 or X bound.

## 1. Exact cut and notation
Use actual assigned odd-a H2, e=4 mod8, with 3 and fixed 313->157->79 removed. The ordinary row multiplier is 2^h5^w, h>=1,w>=0, each remaining label prime 1 mod3 and distinct from 5,313. Binary total w=X and five total h=Y-6 after removal, where Y=floor(log_2(5^X)); binary removed 3 consumes no five-charge. Let B=2^X. As in joint-zero-frontier, a grouped prefix of the joint representation on p<=B achieving 640/939 has r>=1 incomparable open blocks with period (M_j,V_j), reduced theta_j=U_j/G_j, k_j>=2 complete copies (a k=1 is never open at a tied-scale group). Define J_j=gcd(V_j,M_j-1), so G_j=(M_j-1)/J_j; q_j actual bottom, p_j actual top after all k_j repetitions, C_j=G_j q_j-U_j. Let C be the actual downward-closed cut AFTER completing all open blocks. All cut labels <=B, not necessarily all actual labels <=B. Write A_2,A_5 for products of non-open cut roots of each color, A=A_2 A_5, r_i for number of open blocks in each color and r=r_2+r_5. Smooth products of C restricted to each color are D_in,i=2^(H_in,i)5^(W_in,i); D_in=D_in,2 D_in,5. Write D_out,i for products of smooth multipliers on ALL actual omitted rows of that color, H_out,i and W_out,i their sums. In particular W_out,2=X-W_in,2, H_out,5=Y-6-H_in,5. Previous exact zero:
 939 A prod C_j =640 D prod G_j,
where D smooth product before filling open copies. No assumption on factor distribution among the C_j.

Define
 sigma=sum_j 1/k_j, Q=prod_j(q_j-1)^(1/k_j), J=prod_j J_j.
Q is a positive real >=1; all comparisons using it may be raised to lcm(k_j) to get rational/integer comparisons. In fact Q>=6^sigma. All inequalities below hold regardless of cross-block cancellation.

## 2. The cut-root budget from the denominator product
Because gcd(939 A,640 D)=1 (A consists of distinct ordinary roots outside 2,5,3,313), exact zero forces
 939 A | prod G_j.
Also p_j>=1+(q_j-1) M_j^k_j, by theta_j<=1, and p_j<=B. Thus
 M_j < (B/(q_j-1))^(1/k_j),
 prod G_j < prod M_j/J < B^sigma/(Q J),
 A < B^sigma/(939 Q J).                                  (1)
This is a bound on actual cut roots at zero, not on the full source-root product. It exploits ALL cross-cancelling denominators at once; no squarefree restriction on their product. The factors J_j are effective sharpening: prior prime-return shows J_j divisible by each denominator prime forbidden on the block with s<=k_j+1, or any other denominator prime with 2s<=k_j+1. If the preceding expansion of all 313-poles with 313 not dividing V_j has been made, a zero requires at least one 3-pole and at least one 313-pole. Every 3-pole requires t even (all m=-1 mod3) and 3|V_j, and surviving 313-pole has 313|V_j. Thus J>=939 and 939|J (even if the two poles occur in different blocks). No such extra factor is assumed in general (1).

## 3. Separate and joint REMAINING cross-transfer
For actual source normalized factors f_full,2 and f_full,5 after fixed removals, the exact identities are
 rho_2 f_full,2=1+2^-a, rho_2=(3/4)*5^X/2^Y;
 rho_5 f_full,5=1+5^-e, rho_5=(313/160)*2^Y/5^X.
Since actual downward-closed partial abundance is no larger than full abundance, f_in,i>=f_full,i>1/rho_i. Its root product R_in,i=A_i prod_{j in i} p_j. Hence
 D_in,i=R_in,i/f_in,i < rho_i A_i B^r_i.
In particular 5^W_in,2<=D_in,2 and 2^H_in,5<=D_in,5. Rearrange BEFORE using the denominator budget:
 5^W_out,2 > (4/3)*2^Y/(A_2 B^r_2),
 2^H_out,5 > (5/626)*5^X/(A_5 B^r_5).                  (2)
Use A_i<=A, (1), and 2^Y>5^X/2 to get
 5^W_out,2 > 1252*2^Y*Q J/B^(r_2+sigma)
            > 626*5^X*Q J/B^(r_2+sigma),                    (3)
 2^H_out,5 > (15/2)*5^X*Q J/B^(r_5+sigma).                 (4)
Multiplying (2) FIRST avoids counting A twice, yields the stronger joint resource restriction
 5^W_out,2 * 2^H_out,5 > 10*2^Y*5^X*Q J/B^(r+sigma)
                       > 5*25^X*Q J/B^(r+sigma).          (5)
All are strict. Here exterior means ALL omitted actual labels of the respective color, not just those omitted from the chosen finite atom representation. The source corrections are positive regardless of a,e. In logs with z=log_2 5:
 W_out,2 > (1-(r_2+sigma)/z) X + log_5(626 Q J),
 H_out,5 > (z-r_5-sigma) X + log_2((15/2) Q J),
 z W_out,2+H_out,5 > (2z-r-sigma) X + log_2(5 Q J).       (6)
No unproved assumption on distribution of charge outside B. These are useful when coefficients are positive, otherwise may be weak.

For general smooth exterior products (including own h and w beyond cross-transfer) exact telescoping gives D_out,i=R_full,i F_out,i/R_in,i>=R_full,i/R_in,i, with R_full,2=(2^a+1)/3, R_full,5=(5^e+1)/626. Same cut-root estimate gives
 D_out,2 >313(2^a+1) Q J/B^(r_2+sigma),
 D_out,5 >(3/2)(5^e+1) Q J/B^(r_5+sigma),
 D_out,2 D_out,5 > ((2^a+1)(5^e+1)/2) Q J/B^(r+sigma).    (7)
Strict even if a color has no omitted rows, since (1) is strict. This further reserves full exterior mass, distinct from (6).
A binary color with r_2+sigma<=z must have W_out,2>0, so at least one positively five-charged ordinary vertex omitted; thus it is not all modal (even "all pure", w=0, impossible). A five color with r_5+sigma<=z must have H_out,5>0 and hence an omitted ordinary vertex. If r+sigma<=2z at least one of these cross-resources is omitted and terminal zero is impossible.

## 4. Consequences, including arbitrary finite short-block expansion
For r=1, sigma<=1/2. If open block is binary, r_2=1,r_5=0, so
 W_out,2 > (1-1.5/z)X+log_5(626QJ),
 H_out,5 > (z-0.5)X+log_2((15/2)QJ).
If open is five, swap 1.5 and 0.5 in the two coefficients. Thus in BOTH cases neither color can be complete after closing the open block, regardless of exterior structure. At least ~35.3985% or ~78.4662% of binary transfer remains (display only, exact coefficients above). The charged binary vertex is beyond the single-open gap b>640 D M^(k-1) from joint-zero-frontier; after 313 expansion b>2^229. This strengthens previous exclusion of all-modal/single-unary exterior: binary positively charged exterior AND five exterior are always compulsory. Joint unused weighted transfer > (2z-1.5)X+log_2(5QJ).
Using only sigma<=r/2, terminal (no exterior in either color) is impossible for r<=3 since 4.5<2z (2^9<5^4), for all X, not finite search. A color with r_i=0 cannot be complete for r<=4; with r_i=1 and r<=2 it cannot be complete. For r=2 with one open in each color, both must have exterior; in particular positively charged binary exterior. With both opens binary or both five, the color with no opens cannot be complete; binary guaranteed charged if both opens five.

For any chosen integer K0>=1 expand blocks with k_j<=K0 into ordinary base rows before applying grouped peeling; this multiplies representation complexity by at most K0 (max(1,K0)K). All surviving opens have sigma<=r/(K0+1). The above inequalities apply to this new representation; zeros need not persist after expansion, which is fine because previous no-zero bound applies if no zero remains. For K0=6, 16/7<z (2^16<5^7). Thus:
- Every zero with r<=2 necessarily has exterior on BOTH colors, with positive binary exterior five-charge, even when the two opens are on the same color, for r_i+sigma<=16/7.
- No terminal zero with r<=4, since r+sigma<=32/7<2z.
- If r<=9 and r_2<=1 (or r<=16 and r_2=0), binary exterior must be positively charged, independent of other blocks and all exterior shapes. Similarly for r_5 these counts require a five exterior. These are all-size exclusion of specified zero+completion regimes, not exclusion of all these zero states.
General criterion after expansion is r_i+r/(K0+1)<=z or r+r/(K0+1)<=2z. Does not assume open count bounded globally.

There is also a general prime-label gap through (E) in joint-zero-frontier: with T_j=U_j/(C_j M_j^k_j)<=1/[(q_j-1)M_j^k_j] (since C_j=G_j(q_j-theta) and theta<=1), and E Fout=prod(1+T_j)<=939/640, every omitted prime b satisfies
 b>(640/939)/sum T_j >= (640/939)*6*2^(K0+1)/r.
Here use T_j<=1/[(q_j-1)M_j^k_j], q_j>=7,M_j>=2. The final strict inequality comes from E>1. Thus by any finite chosen expansion threshold, the compulsory exterior charged vertex must lie above this explicit threshold whenever r_2+r/(K0+1)<=z. This is not an assertion that all omitted primes exceed 2^X; no bound on their actual size or number. For the one-open case the prior much stronger b>640D M^(k-1) remains.

## 5. Adaptive short-block expansion and label-sensitive refinement
The cutoff B can be replaced in the bound on prod M_j by the actual top labels. In particular with P_i=prod_{j in i}p_j and Lp=prod_j(p_j-1)^(1/k_j),
 A<= Lp/(939 Q J) with strict inequality (G_j<M_j).
Then (2) holds with B^r_i replaced by P_i in its first step, so
 5^W_out,2 >1252*2^Y*Q J/(P_2 Lp),
 2^H_out,5 >(15/2)*5^X*Q J/(P_5 Lp),
 5^W_out,2*2^H_out,5 >10*2^Y*5^X*Q J/(P_2 P_5 Lp).
These also apply to any grouped zero of an arbitrary downward-closed prefix, even one not defined by B=2^X. No extra assumption on how large the actual open top labels are. In particular the original cutoff estimates follow from P_i<=B^r_i and Lp<=B^sigma.

Let b0 be the ORIGINAL number of repeated blocks in a representation, necessarily b0<=K. If b0=0 no grouped zero is possible. For b0>=1, expand every block with k<=4b0 into ordinary base rows. Then every surviving open k>=4b0+1, r<=b0 and sigma<=b0/(4b0+1)<1/4. Since 2+1/4<log_2 5 (2^9<5^4), (6) implies in ANY resulting exact-zero state:
- If binary exterior has zero five-charge W_out,2=0, there are AT LEAST 3 binary open blocks.
- If five exterior is empty (H_out,5=0), there are AT LEAST 3 five open blocks.
- A terminal zero requires at least 3 open blocks in EACH color, hence at least 6 total.
If one color has <=2 long open blocks there, its corresponding cross-transfer remainder is strictly positive. The complexity cost of this adaptive expansion is <=4b0*K, and N'<=max(2,4b0)*K for its folded corrections (expanded block kt<=4b0 t, unexpanded t+1<=2t). If no zero occurs use the previous elementary bound with N'. This does not exclude high-complexity zeros with arbitrary remaining transfer. The expansion threshold is chosen from the given representation, not from any assumed solution-size cutoff.

For one-open states with all denominator primes already amplified by prime-return (e.g. k>=max_{s|939A}s-1), G=939A and J>=G, so even (1) sharpens to A< B^(sigma/2)/(939 sqrt(Q)). Formula (2) then gains by replacing sigma with sigma/2 and Q with sqrt(Q) in the versions using 1252,15/2,10; alternatively retain actual J for best bound. This refinement does not assume all divisor primes are small in general.

## 6. Limits and sources
These constraints do not contradict a large exterior which contains the required share of the transfer. No bound on r or on the magnitude of exterior cross-transfer smaller than the derived lower bound, so no unrestricted X,a,e upper bound, no H2 closure or Lean verification. Under original representation or any expanded one, the previous rational peeling theorem remains available if none of its grouped prefixes is an exact zero. Finite checker verifies integer inequalities and synthetic algebraic controls only, NOT prime paths or actual UPN existence.
- Joint zero frontier: https://github.com/miracleyacchi-lab/open-math-research/tree/8974f33e4c15d186acf79a3a0a2c81417a7be6d8/Erdos1052/Reports/joint-zero-frontier-20261215
- Joint rational peeling: https://github.com/miracleyacchi-lab/open-math-research/tree/f4573c9605611c76ee4572fb25a946d40e4b435f/Erdos1052/Reports/joint-rational-peeling-20261215
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
