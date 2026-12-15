# Joint rational peeling with folded periodic corrections and simultaneous pole obstruction
2026-12-15 JST. Continuation of joint-prefix-complexity (commit 7264e8c54d3e2c998b88fe12455feb0592a23621). Eliminates the X-dependent Matveev constant for a large class of mixed/even period representations by using the fixed combined abundance target. New folded decomposition protects the REDUCED period denominator, uses <=2K terms, and still has prefix height bounded by the sum of log scales. First-zero alternative forces simultaneously open 3 and 313 poles; finite expansion removes all 313 poles with nonzero translation mod313. All claims are necessary for actual H2 solutions in the assigned odd-a branch; no absolute X bound, H2 closure, or Lean verification.

## 1. Joint fixed rational target and exact scope
In the exact odd-a single-five H2 setting, retain p<=B=2^X from both source forests after removal of the actual isolated binary 3 and the actual five-root component 313->157->79. X,Y are as before; each remaining ordinary prime (and each child) is 1 mod3 and distinct from 313. Rows p+1=m prod(children), m=2^h5^w, h>=1,w>=0, hence m=-1 mod3. For the full union of these two downward-closed prefixes, let f=reciprocal of their joint abundance. Previous localized theorem gives separately 0<rho_i f_i(B)-1<=exp(-X/4) for X>=256, where rho_2=3*5^X/(4*2^Y), rho_5=313*2^Y/(160*5^X). Their product rho=939/640 is constant. Hence
 0<rho f-1<=3 exp(-X/4)<=exp(-X/5) (X>=256).              (1)
No bound on omitted rows, primes, or branch counts. This uses the earlier exact odd-a reduction, not a claim about all UPNs.

## 2. Folded period corrections with protected reduced denominators
Represent the finite UNION prefix by base vertices and disjoint nonempty unary blocks, each with k>=1 repeats of even smooth multipliers m_1,...,m_t (no restriction on t parity). K=#base+sum t. At a base row with descendant smooth product D, normalized recurrence is product of child values minus 1/D. Its negative correction scale is D.
At a repeated block with lower product D0, let M_j=prod_{i<=j}m_i, M=M_t, V=sum_{j=1}^t M/M_j, D1=D0*M^k. One copy acts x->Mx-V (indeed V=sum suffix products); define G=(M-1)/gcd(V,M-1). The normalized finite correction to subtract is C*(1-M^-k), C=V/[D0(M-1)]<=1/D0. Use these signed normalized corrections:
 -1/(D0 M_j), j=1,...,t-1, scale D0 M_j;
 -R, R=C-sum_{j<t}1/(D0 M_j)
       =(1+sum_{j<t}1/M_j)/[D0(M-1)], scale D0 M;
 +C/M^k, scale D1.
Their sum is the exact finite correction with minus sign. There are t+1 corrections; overall N=#base+sum(t+1)<=2K. All scales are positive integers. Direct magnitude=1/scale; residual R<=4/(D0 M); positive closing magnitude <=1/D1.
Process all corrections in order of nondecreasing scale, restoring ALL at each tied scale together. Local direct negatives precede residual, which precedes or ties the closing positive. The local partial correction is never positive and never below -1/D0, because prior negatives sum to at most C and the closing correction is <=C. At base vertices it is 0 or -1/D. Induction: all normalized partial values lie in (0,1] and each partial unnormalized value (smooth product times normalized value) is >=2. At leaves multiplier>=4; at nonleaf base m>=2 and child unnormalized values>=2; at blocks partial unnormalized value >=M^k(P0_partial-1)>=2. Therefore replacing one correction changes the forest value by at most its magnitude (propagation through products <=1). At ties, for the Lipschitz estimate one may order negative terms before positives; the same positivity proof applies to such intermediate states.

Crucial denominator observation at each completed scale group:
- At a base row its local correction denominator divides D when restored.
- At a block before residual, the local sum denominator divides D0 M_j for last restored direct term j (or is 1).
- After residual but before closing, local sum is exactly -C and its denominator divides D0 G<=D0 M.
- After closing, sum is -C(1-M^-k), whose denominator divides D1 since V*(M^k-1)/(M-1) is integral.
So local correction denominator divides a product bounded by the LAST scale of that node or block, and has no ordinary primes except divisors of G from the middle stage. In the normalized forest recursion each monomial contains at most one local correction from each distinct node/block; induction gives a common denominator dividing the product of local correction denominators. For group prefix f_l (l is number of restored corrections, counted with multiplicity), set S_l=sum ln d_j over restored scales. Then den(f_l)<=exp(S_l), 0<f_l<=1, and
 |f-f_l|<=4N/d_next.                                    (2)
At a group of scale D, call block OPEN when D0 M<=D<D1. Only open blocks can contribute any denominator prime outside 2,5. This gives the stronger reduced-denominator protection, not the earlier (M-1)-based criterion. Ties are atomic groups to avoid spurious intermediate open intervals for k=1.

## 3. Elementary peeling theorem and quantitative first-zero alternative
For any group prefix define Lambda_l=(939/640) f_l-1. If nonzero, the rational denominator bound gives
 |Lambda_l|>=1/[640 den(f_l)]>=exp(-S_l)/640.             (3)
This holds without Baker/Matveev, independent of X. By (1),(2), |Lambda_l|<=exp(-X/5)+8N/d_next before end.
Set Z=ln(10240 max(1,N)), z_l=Z+S_l. Stop if X/5<=S_l+ln1280. If not stopped and Lambda_l!=0, (3) implies
 d_next<=10240 N exp(S_l), ln d_next<=z_l.
For a group with g>=1 corrections of scale d_next, z_next=z_l+g ln d_next<=(1+g)z_l<=2^g z_l. Thus at every prefix reached before stopping or first zero, z_l<=2^l Z. At the final prefix Lambda_N>0 by (1), and stopping is compulsory if no earlier zero occurs.
Consequently for arbitrary representations either
 X<=max(255, 5 ln(10240 max(1,N))*2^N),                 (4)
or an exact-zero group prefix f_l=640/939 has occurred before stopping, with all restored scales satisfying ln d <=2^l Z. In the latter case den(f_l)=939=3*313 (in lowest terms); therefore some OPEN block has 3|G and some OPEN block has 313|G. These may be the SAME block. Their open intervals overlap at the actual processed scale. Moreover for each such block D0 M<=d and hence ln M<=2^l Z. No claim that an overlapping pair is sufficient for zero. This is a dichotomy for all mixed/even templates. If no such simultaneous overlap is possible in the representation, (4) is unconditional relative to that representation.

In particular, if every template has odd length then m_i=-1 mod3 implies M=-1 mod3, so no 3 pole. Constant-multiplier runs qualify. More generally (4) holds if all G avoid 3, OR all G avoid 313, or the open intervals for these two types never overlap. This includes some even periods with M=1 mod3 but V divisible by the full 3-power in M-1.

For protected representations, N<=2K implies
 X<=max(255, 5 ln(20480 max(1,K))*4^K).
Along unbounded X in this class, K>=(1/2-o(1))*log_2 X, and N>=(1-o(1))*log_2 X (if N>(ln X)^2 trivial; otherwise ln Z=O(ln ln ln X)). This is for the joint two-color prefix, not independently for each color. Earlier separate Matveev theorem remains valid for unrestricted templates, regardless of exact-zero obstruction here. Choosing old two-atom pure-doubling compression (atomic-peeling) gives N=2 times joint critical count and same rational nonzero proof because scales=denominators smooth; hence joint critical count >=(1/2-o(1))*log_2 X for all actual solutions. This last statement makes no additional assumption on full forests, since every prefix admits such compression. Likewise the sum of minimal odd-period complexity across colors has this logarithmic lower bound.

## 4. Remove low-order 313 poles and isolate genuine higher-power resonance
For a block with 313|G, necessarily M=1 mod313. If 313 does not divide V, the successive copy-end labels obey q_j=q_0-j V mod313. Since all labels are outside the fixed component and none equals or is divisible by 313, q_0 !=0 mod313. Some j in [1,312] satisfies q_j=0 mod313; thus actual repetition count k<j<=312. In particular expand this block into kt<=312t base rows. This local prime-return argument has no hypothesis about the other blocks.
Perform this expansion for every block of this type before folding. Write T=sum t of expanded blocks, original K as above. New atom count N'<=2(K-T)+312T. Hence (4) with N' holds unless a zero has simultaneous open poles with
 (i) 3|G: t even and 9|M-1, since m_i=-1 mod3 implies V=0 mod3 for even t and 3|G means v3(M-1)>v3(V)>=1;
 (ii) 313|G: after the expansion, 313|V, so v313(M-1)>v313(V)>=1, implying 313^2|M-1.
If both exceptional poles belong to one block, M=1 mod(9*313^2)=1 mod881721. If not, their scale intervals must overlap. In particular (4) with N'<=312K holds whenever no 313^2-resonant open pole survives, even if arbitrary odd and even periods occur. This is an exact all-size exception test, not a proof that higher-power resonances are impossible. Residual factor criterion G|M-1 is only a necessary pole support, not an assertion that every such prime actually appears in the final prefix denominator.

## 5. Scope and sources
The strengthened log-growth result concerns combined prefix complexity. No absolute upper bound on X,a,e has been obtained since the required complexity can grow. Even unrestricted representations with both resonant types may have zeros, and are not declared impossible. No formal Lean proof, official closure, or priority claim.
- Previous localized proof: https://github.com/miracleyacchi-lab/open-math-research/tree/7264e8c54d3e2c998b88fe12455feb0592a23621/Erdos1052/Reports/joint-prefix-complexity-20261215
- Prior atomic-peeling/PROOF.md: two-atom smooth-denominator compression (local archive); prior unrestricted_template_transfer/PROOF.md: affine return.
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- check.py: exact rational synthetic controls, not a finite verification of the general theorem or UPN search.

## 6. The simultaneous congruence exception is algebraically nonempty
Take a length-two smooth word m_1=2^39*5^58, m_2=2^39*5^2. Both multipliers are -1 mod3. Here M=2^78*5^60 and V=m_2+1. Direct integer arithmetic gives M=1 mod881721, V=0 mod939, V!=0 mod9 and V!=0 mod313^2. Thus 3 and 313 both divide the reduced G. This is an arithmetic word, NOT asserted to occur on a prime path or in any actual UPN. It demonstrates that the displayed multiplier congruences do not alone contradict the remaining simultaneous resonance. Excluding it requires additional prime/forest/source information.
