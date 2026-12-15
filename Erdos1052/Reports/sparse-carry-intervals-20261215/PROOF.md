# Sparse carry intervals: near-linear local logarithmic cost, stronger divisor-chain budget, and compressed odd binary exponent and hidden height
2026-12-15 JST. Exact assigned single-five odd-a H2, continuing multi-mark-resultant-threshold. New all-size theorem: refine former parity carry count using geometric growth of NONZERO carry coefficients between source coefficient positions, and count those positions by top-prefix sets of an arbitrary forest. For e=4u, this reduces the main exponent in the earlier divisor-chain cap on 4e from 4X/(Omega(u)+1) to 2X/(Omega(u)+1), up to explicit polynomial factors. Also: higher-modulus visible-support bound and polynomial cap on e for bounded five-side leaf count; exact mixed packet variant; on binary side a compressed carry bound on TOTAL odd exponent a using the protector 3 (odd modes), and the more general hidden-height bound, with no restriction on lengths of compressed runs. No absolute bound on X or odd a, full H2 proof, or Lean verification.
Provenance correction: the previous threshold result e<=X+L(2^Y-1) was weaker than the previously archived elementary e<2^Y<5^X from five-frontier-valuation (local deliver/PROOF.md §2); cumulative-path-cutoff also already used arbitrary antichains and charged width. These earlier results are retained. The new work concerns carry-INTERVAL costs, not a claim of discovery of an upper e(X) bound.

## 1. Setting, definitions, polynomial norm and support
n=2^a 5^e prod p, a odd, e=4 mod8, e>=41, distinct ordinary primes p outside 2,5; original balance
  (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p.
Unique supply gives disjoint complete ordinary trees with rows p+1=2^h 5^w prod(child p), h>=1,w>=0.
X=sum binary w, Y=floor(X log_2 5)=sum five h; X>=1 (actual X>=33), e>=X; ordinary abundance product F<2. Binary root 3 is isolated; five root 313 has complete tree 313->157->79 with H=6,W=1. The full five root product is (5^e+1)/2 and after deleting 3 the nonbase binary root product is (2^a+1)/3. These exact identities and e=4 mod8 are inherited from the prior odd-transfer-coloring and internal-mark-order-budget. Odd prime factors of u=e/4 are >=11, by earlier all-size divisor exclusions cited in parity-carry-divisor-chain; if not using that dependency, replace 11/10 by 3/2 in Section 5.

For a complete five-side forest let H=sum h, W=sum w, K=#ordinary vertices<=H, L=#ordinary leaves. For source factor Q=D prod roots define P_v(T)=2^h_v T^w_v prod P_child(T)-1 and P=D prod P_root. D=1 for any odd quotient packet; D=2 for full five source. P(5)=Q, deg P=W, P==D mod2 coefficientwise. Denote coefficient absolute sum by ||.||.
Recall and prove norm:
  ||P_v||+1 <=2^(L_v) 2^(H_v).
For leaf, c+2<=2c, c=2^h>=2. For internal v, ||P_v||+1<=c prod||P_u||+2<=c prod(||P_u||+1), since c>=2 and at least one child exists, every child norm>=1. Induction proves. Multiplying across a nonempty forest gives
  ||P||+D<=D 2^(H+L).                                  (1)
This is the prior parity-carry norm, not new here.

An ancestor-closed subset A of the forest is one containing all ancestors of each vertex it contains (possibly empty, possibly full); equivalently reveal roots downward, cut at all first unrevealed vertices. Let I=#such subsets. Expand by either continuing through a row or choosing -1 and ignoring the descendants. Each A contributes one signed monomial
  (+/-) D 2^H(A) T^W(A).
Hence support(P) has size <=I, even if coefficients cancel or combine. I<=2^K. Select one child per nonleaf, partition into L disjoint upward paths, with lengths l_i (#vertices). An ancestor-closed subset intersects each path in a top prefix, so its length-vector is injective:
  I<=prod_i(l_i+1)<=(1+K/L)^L for L>=1.                (2)
Moreover #A with H(A)<k is <=sum_(j=0)^(k-1) binom(K,j), and <=binom(k-1+L,L) by nonnegative integer prefix lengths of total <=k-1. Empty forest convention I=1, L=K=0. The sources considered below are nonempty. This support count counts configurations of selected vertices, not actual prime sizes.

## 2. Geometric carry-interval lemma
Let integer U(T) vanish at integer B>=2 and R=U/(T-B) in Z[T]. Writing coefficients r_i,u_i (zero outside support),
  r_(i-1)=B r_i+u_i,   (B-1)||R||<=||U||.              (3)
The second is the reverse triangle inequality. Suppose R has n nonzero coefficients in selected contiguous intervals, each contained within runs of zero u_i transitions, and split them into s nonempty runs. In a run of length d, the nonzero integer carries have absolute sizes in geometric progression of ratio B, starting at >=1; sum >=(B^d-1)/(B-1). Consequently
  n <= s log_B(1+(B-1)||R||/s)
    <= s log_B(1+||U||/s).                              (4)
Use Jensen or AM-GM on the s positive B^d. The function s log_B(1+A/s) is increasing for s>0 (differentiate, ln(1+x)>x/(1+x)); thus any upper bound on run count may replace s. If no selected positions, trivial. For a whole interval with all carries nonzero and at most t nonzero transitions u_i, run count <=t+1. For B odd, when all but a specified subset of carries are even, split at nonzero u_i and discard the even runs: parity is preserved by zero transitions, so the same count applies to odd carries. This is a new interval improvement over counting each odd coefficient separately. It uses exact integer recurrence, not an approximation.

## 3. Full five source and arbitrary odd quotient
Full source: P(5)=5^e+1, D=2; U=P-1-T^e. Since W=e-X<e, R has degree e-1. In F2[T], (T+1)R=1+T^e, hence all e coefficients are odd. Only P's support may interrupt internal transitions. From (1),(2),(4):
  e <= (I+1) log_5(1+2^(Y+L+1)/(I+1)).               (5)
In particular for fixed L>=1, K<=Y, e=O_L(Y^(L+1))=O_L(X^(L+1)), with no assumption of bounded path lengths, distinct own charges, or synchronized multipliers. This complements, rather than replaces, the earlier e<2^Y and charged-width bounds. Even if L grows, use I<=prod(l_i+1), or 2^K, and take the minimum of both old/new caps.

Odd quotient Q=(5^(mt)+1)/(5^m+1), t>=3 odd, mt dividing e by an odd quotient: Q odd, nonempty forest (Q>1, Q coprime to 5), D=1. Put N=m(t-1), U=(1+T^m)P-1-T^(mt). Q<5^N and QF=2^H5^W,F<2,H>=1, so W<N. R degree mt-1. Mod2,
 (T+1)R=T^m+T^(mt), so carry positions m,...,mt-1, length N, are ALL odd.
At most 2I nonzero internal transitions. By (1),(4),
  N <= (2I+1) log_5(1+2^(H+L+1)/(2I+1)).             (6)
Since I<=2^H, L<=H, monotonicity gives
  N < (2^(H+1)+1) log_5(1+2^L)
    <= (2^(H+1)+1)(L+1)/log_2 5.
For H>=2, 2+2^-H<=9/4<log_2 5 (5^4>2^9). Thus
  N < 2^H(L+1) <= 2^H(H+1).                            (7)
The H>=2 restriction is harmless for e=4u nonbase quotients: m>=4,t>=3 =>N>=8, but H=1 implies K=L=1,I=2 and (6) gives N<=5 log_5(1+8/5)<5. Old local parity budget was 2N<=2^(H+L); (7) is substantially stronger when L is large. Both bounds can be retained for small L. Exact support version (6) also improves cost when K<<H, or bounded L irrespective of H.

## 4. Higher 2-adic carry version, and arbitrary mixed packets
Higher modulus: in a run with u_i==0 mod 2^k and carries odd (k>=1), if k+1 consecutive actual coefficients all have |r_i|<2^k/10, then multiplication by 5 never wraps modulo 2^k and the next coefficient, also in (-2^(k-1),2^(k-1)), is exactly 5 times the previous. After k steps 5^k>2^k, impossible. Therefore every group of k+1 positions inside a homogeneous run has one coefficient of abs >=2^k/10. Partition by resets u_i not divisible by 2^k; if at most s runs cover n odd carries,
  n < (k+1)(s+10||R||/2^k)
unless n=0, in which case the weak inequality is enough. Use <= instead of < throughout if desired; no result depends on strictness here.
Define I_k=#ancestor-closed A with H(A)<k (I_0=0). D=1 implies coefficients of P outside at most I_k positions vanish mod 2^k; D=2 uses I_(k-1). Consequently
  e <= (k+1)(I_(k-1)+1+5*2^(Y+L-k)),                   (8)
  N <= (k+1)(2 I_k+1+5*2^(H+L-k)).                     (9)
All k>=1, no modulus-size restriction; use previous binomial or path-prefix upper counts. Even if a support is large, low-height support can be small. For example with k=ceil(Y/2), I_(k-1)<=2^(k-2+L) for k>=2 using binom bound, and (8) yields e<=8(Y+2)2^(Y/2+L) (deliberately rounded constant). It improves e<2^Y asymptotically in e.g. L<=(1/2-delta)Y. This is supplementary to the stronger exact sparse bound in low-L regimes.

Mixed individual packet: d>1 odd divisor of u, R0=rad(d), m=4d/R0, Q=Phi_(2R0)(5^m), N=m phi(R0). Put T0(z)=Phi_(2R0)(z), U=P-T0(T^m). As shown in parity-carry §5, the polynomial T0(z^m) is reciprocal of even degree N and equals 1 at z=1, so (T0(z^m)+1)/(z+1) in F2[z] has weight N/2. For clarity: quotient coefficients q_i=sum_(j=1)^i t_j have q_i+q_(N-1-i)=1 by reciprocity and t_0=t_N=1. Thus R has exactly N/2 odd coefficients in 0,...,N-1, regardless of cancellations at higher degrees. Split into zero-transition runs, discard even runs. With s=I+|supp T0|+1,
  N/2 <= s log_5(1+(2^(H+L)+||T0||)/s).                (10)
For R0=vq, q prime not dividing v, v>1, A(z)=Phi_(2v)(z). The exact identity A(z^m)T0(z^m)=A(z^(mq)) gives U=A(z^m)P-A(z^(mq)). Its mod2 carry is sum of two reciprocal carry quotients of weights m phi(v)/2 and mq phi(v)/2, so weight >=N/2 by triangle inequality on support. Thus, setting s=|supp A|(I+1)+1,
  N/2 <= s log_5(1+||A|| 2^(H+L)/s).                  (11)
For v=1, Section 3 applies. These improve the previous linear carry weight bounds with actual coefficient positions; no assumption on radical, coefficient height or m. Use the minimum of (10),(11) and the old bounds, not a claim of uniform superiority.

## 5. Global optimized divisor-chain budget in the actual e=4u branch
Let q_1>=...>=q_k be the prime factors of u with multiplicity; k=Omega(u)>=1, q_i>=11 by the earlier divisor exclusions. Write E_0=4, E_i=4 prod_(j<=i) q_j. Their quotients Q_i=(5^E_i+1)/(5^E_(i-1)+1), i>=1, and the base 5^4+1 are pairwise disjoint factors. Each ordered quotient has ordinary height H_i and L_i leaves with H_i>=2. The fixed base has H=6, so sum H_i=Y-6. Apply (7) in each:
 E_(i-1)(q_i-1) < 2^H_i(L_i+1).
Multiplication gives the sharper exact resource inequality
 prod_i E_(i-1)(q_i-1) < 2^(Y-6) prod_i(L_i+1)
 <= 2^(Y-6) [1+(Y-6)/k]^k.                            (12)
Ceilings, actual path lengths and I_i can strengthen this. Sorting primes decreasing maximizes product_i E_i; their log weighted sum is at least
 sum_i log2 E_i >= ((k+1)/2) log2(4e)-2
by the elementary rearrangement inequality (sum weights k,...,1 times decreasing log q_i). Since (q_i-1)/q_i>=10/11, (12) yields
 ((k+1)/2) log2(4e) < Y-4 + k log2[(11/10)(1+(Y-6)/k)],
 BOX: 4e < 2^[2(Y-4)/(k+1)] [(11/10)(1+(Y-6)/k)]^[2k/(k+1)].     (13)
If the prior q_i>=11 exclusion is not used, replace 11/10 by 3/2. This halves the principal exponent compared with old parity theorem 4e<5^[4X/(k+1)] at fixed k, up to explicit polynomial factor. It also improves e<2^Y for fixed k>=2 as X grows. In varying k regimes take the minimum of exact (6),(12),(13), e<2^Y and earlier packet bounds. No assertion of dominance for every small parameter and no absolute X bound.

## 6. Odd binary side: compressed hidden-height carry bound
Remove isolated root 3. Write H=a-Y-2, W=X, and P_B(z)=3 prod_root P_v(z), P_v=5^w z^h prod_child P-1. P_B(2)=2^a+1, deg P_B=H<a. For ancestor-closed A in that forest write H(A),W(A). Top-prefix expansion is
 P_B=3 sum_A (+/-)5^W(A) z^H(A).
Define D_j=max{H(A):W(A)<j}, for 1<=j<=X. Thus deg(P_B mod 5^j)<=D_j. In particular D_1 equals the total height on the part above the first positively charged vertices; delta_1=H-D_1 is the TOTAL height of their disjoint complete subtrees. More generally delta_j=H-D_j is the minimum removed height to erase enough charge (X-j+1). This is exactly the complementary local threshold in localized-prime-power-carry. D_1 may be unbounded; we do not assume it bounded.

Use a selected-child path cover with L paths; independently choose modal height k_i>=1 with 4 not dividing k_i (so 5 does not divide 1-2^k_i). Partition each path into maximal consecutive pure unary rows (w=0, exactly one ordinary child) of height k_i, and singleton blocks of everything else. Let m_i=#blocks, J=prod(1+m_i), G(z)=prod(1-z^k_i), K_G=sum k_i. Empty conventions if appropriate. We now bound whole compressed polynomial support:
  ||G P_B|| <= 3*5^X 2^L J,  |supp(G P_B)| <=2^L J,  ||G||<=2^L.   (14)
Proof: write P_B via complementary antichain expansion, one cut at most per path, with term 3*(-1)^|C|5^(X-W(C)) z^(H-H(C)), where H(C),W(C) are complete removed subtree sums. Group cut choices pathwise by block or none. Within a pure unary constant-height run, descendant W_v is constant, H_v increases by k_i, and compatibility with every off-path cut is identical along the run (no branch in it). Thus for each compatible block tuple, the sum over positions of each chosen run becomes an interval geometric series. Its denominator 1-z^k_i cancels that path factor of G; the resulting product has at most two monomials per path, including singleton and no-cut choices. All exponents are nonnegative after extracting z^(H-sum maximal selected H_v), since those selected vertices form an antichain. Each coefficient before collecting is <=3*5^X in magnitude, as the removed subtrees are disjoint. Sum over at most J block tuples proves (14). This reuses the compression device of localized_carry but applies the resulting SUPPORT to the whole source carry, rather than using only its norm on a bounded neighborhood.

Set U=G(P_B-1-z^a), R=U/(z-2). By (3),
 ||R|| <= ||U|| <= 3*5^X 2^L J+2^(L+1).
If D_j+K_G<a, in the interval of carry coefficients D_j+K_G,...,a-1 the top carry r_(a-1)==-G(2) mod 5^j is a unit (calculate by descending synthetic division of -z^a G, since all other terms above that degree are zero modulo 5^j). The entire interval then satisfies r_(i-1)==2 r_i mod 5^j since intervening coefficients U_i vanish mod5^j. Thus every carry there is nonzero. If D_j+K_G>=a the claimed inequality below is automatically true.
For j=1 (indeed any j), within that interval exact transitions can reset only at support positions of GP_B: -G has degree <=K_G and -z^a G has no degree below a. Set s=2^L J+1. From (4) and (14),
 a-D_j <= K_G+s log_2(1+||U||/s)
        <= K_G+(2^L J+1)(X log_2 5+2),                 (15)
using 1+||U||/s<=3*5^X+3<=4*5^X. In particular for j=1,
 BOX: Y+2+delta_1 <= K_G+(2^L J+1)(X log_2 5+2).        (16)
It bounds ALL height below the first positively charged rows (simultaneously, not just minimum subtree). It imposes no limit on number of repeats per compressed run or individual heights. If all k_i=1, K_G=L. For fixed X,L,block counts, the hidden height delta_1 is effectively bounded even with arbitrarily long pure rays above them. It does not bound D_1 and therefore is not an unrestricted bound on a. Do not assert general bounded complexity or that every long pure stretch lies below a charged row.
Higher modulus variant: in the above homogeneous unit carry segment mod 5^j, any 3j+1 consecutive coefficients must include one of abs>=5^j/4. Otherwise no modular wrap and all grow by a factor 2 at each step, impossible because 2^(3j)>5^j. Thus
 a-D_j <= K_G+(3j+1)[1+4(3*5^(X-j) 2^L J+2^(L+1)/5^j)]. (17)
Combine with (15) for all j; for j=X, delta_X is the minimum complete subtree height of a positive-charge row (since a cut erasing any positive charge must remove at least one such subtree). At j=1 the exact-gap bound is often much stronger. The binary result is geometric hidden mass control, not an absolute X/a cap. The local carry theorem of localized_carry deals with different local forests and can be stronger for specific j.

### 6.1 Stronger odd-a result: protection by 3 removes the visible-height term
There is a stronger argument in the actual odd-a branch, where every pure unary row has odd h (all nonbase labels 1 mod3 imply h+w odd). Choose EACH modal k_i odd (not merely 4 not dividing k_i), e.g. k_i=1. Then G(-1)=2^L, a unit mod3, and the protected source P_B is identically 0 mod3. Thus
 R = G(P_B-1-z^a)/(z-2) == -G(z)(1+z^a)/(1+z) mod3.
Since a is odd, (1+z^a)/(1+z)=1-z+z^2-...+z^(a-1). For every index K_G<=i<=a-1 (if any), all coefficients of G enter the convolution; hence
 r_i == -(-1)^i G(-1) !=0 mod3.
This interval has length a-K_G, independent of D_1 or delta_1. Within it the only exact resets are coefficients of G P_B (as in (15)). Apply (4), (14) and the same ratio estimate:
 BOX: a <= K_G+(2^L J+1)(X log_2 5+2).                (18)
If a<=K_G trivial. This full-a bound needs no cutoff of large rows, no constraint on visible pure height, no fixed run lengths, and only uses odd mode heights and bounded compressed structure for a FINITE upper bound in terms X. It improves the hidden-height estimate (16) under the stronger odd-mode condition. It is still not absolute, since L,J,K_G or X can grow. The earlier template/odd-run-complexity results already give other conditional bounds; we claim the direct protected carry interval and its particular path-block budget, not the first conditional a bound.

For all k_i=1, K_G=L. Let T count pure unary rows with h>1, C count positively charged unary rows, Bnum the branching-row count, and r_i the number of nonmodal vertices on path i. Every path terminates at a nonmodal leaf, so #maximal pure h=1 unary runs on that path<=r_i, m_i<=2r_i. All nonmodal rows are leaves, branching, positively charged unary, or pure unary h>1. Thus
 sum r_i=L+Bnum+C+T <=2L+X+T,
J<=prod_i(1+2r_i) <=(1+2(2L+X+T)/L)^L.
For L>=1, (18) yields
 BOX: a <= L+[2^L(1+2(2L+X+T)/L)^L+1](X log_2 5+2). (19)
For fixed X,L this is polynomial in T of degree L; it is independent of the number of pure h=1 rows, their distribution and the individual heights of the exceptional singleton rows. The previous odd-run-complexity bound with arbitrary-height interval compression used degree equal to the number of core vertices, potentially larger than L. Both can be used. In particular arbitrary-length h=1 stretches cannot alone cause an a-unbounded family with X,L,T fixed. This is a rate restriction (some of X,L,T must diverge), not a proof they are bounded.

## 7. Sources, status
- Previous direct result: https://github.com/miracleyacchi-lab/open-math-research/blob/e24ed8abd8cce3ab610ac350431939fa0ae6d7fa/Erdos1052/Reports/multi-mark-resultant-threshold-20261215/PROOF.md .
- Earlier stronger broad e bound (local deliver/PROOF.md): [five-frontier-valuation-20261215](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/five-frontier-valuation-20261215/PROOF.md), Section 2; e<2^Y<5^X.
- Prior [parity-carry-divisor-chain-20261215](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/parity-carry-divisor-chain-20261215/PROOF.md) (local parity/PROOF.md): norm and mod2 quotient/reciprocal identities, old divisor budget (H), mod5 degree. 
- Prior cumulative-path-cutoff-20261215 (local cumulative/PROOF.md): charged-width and source antichain.
- Prior [localized-prime-power-carry-20261215](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/localized-prime-power-carry-20261215/PROOF.md) (local localized_carry/PROOF.md): weighted antichain and independent pure-run compression. Here full compressed support and global hidden-height interval, not a claim to have discovered the compression.
- Prior odd transfer setup: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215 .
- Official exact H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .
All arithmetic proofs above use no external transcendence estimate, no assumption of fixed a/e/X, and no enumeration cutoff. Regression checks are not an all-size proof by sampling. No absolute bound on X, no absolute bound on odd a, no genuine H2 witness, no official submission or Lean validation. The remaining unbounded variables include X and potentially growing binary leaf/nonmodal/block complexity. The full-a theorem (18) removes visible pure height D_1 from its hypotheses for odd modes, but does not cap the other variables. The explicit strengthened bound (13) alone cannot exclude all possible exponent shapes.

## 8. Exact regression replay
Two byte-identical runs (SymPy used for cyclotomic/factor controls, otherwise Python exact integer/rational arithmetic): 1,500 generic carry-interval profiles, 480 higher-modulus runs, 95 synthetic full-source and 95 synthetic quotient values with parity, 128 mixed complementary profiles, 1,600 random forest support/compression profiles (487 path profiles containing pure-run rows), 5 complete local source/quotient forests, 708 synthetic binary value-identity higher-modulus profiles, 3,000 weighted divisor-chain profiles, 939 synthetic full odd-a value-identity mod-3 protected carry controls, and three additional complete local odd-a root-product controls (not actual H2, ordinary 3 may recur). The tests separately establish the arithmetic identities and inequalities in the finite fixtures, not prevalence of the target H2 hypotheses. Source-blind synthetic trees do not claim any primality or actual UPN; the local prime forests are not asserted simultaneous global UPNs.
