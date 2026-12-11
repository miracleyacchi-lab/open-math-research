# Prime-pair anchor bound for the exponent radical; minimum-rank prefix refinement

2026-12-11 JST. M/C/O: mathematical deduction and executed finite regressions; original H2 and both official R2 children remain OPEN. The actual official R2 definition was read, blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. This report treats its odd-e subset, not a change of the original domain. R5 counts nonleaf TRUE five-source roots, not the official internal exception count K. Credit squarefree-order-budget-20261204, mixed-leaf-bound-20261203, odd-rank-absolute-count-gap-20261211, odd-prime-power-leaf-obstruction-20261211, wieferich-matching-leaf-packets-20261211, and source-free-prefix-20261204. Targeted prior comparison; no exhaustive archive or priority audit.

## 1. Exact setup and rederived leaf-only squarefree order restriction

Use exact E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, ordinary distinct primes outside 2,5, e odd>1. Uniqueness of ordinary supply makes all ordinary trees disjoint. 3 occurs as a singleton five-source leaf; e is coprime to 3. All other ordinary p are 1 mod3. Every exponent prime q|e is 1 mod6: the quotient (5^q+1)/6 is q mod3 and has only ordinary prime factors 1 mod3, different from3. In particular q>=7. For d>1|e define Q_d=Phi_(2d)(5). Its ordinary root factors are distinct primes of exact order 2d for 5; a smaller order would duplicate a factor in another packet. A leaf-only packet has every root p a leaf, so p=2^h-1 or p=2*5^w-1 (w positive even). For the mixed case quadratic reciprocity gives (5/p)=1 from p=-1 mod5, so the even order forces p=1 mod4 and h=1; mod3 gives w even.

For squarefree d>1|e, let m=P^-(d), ell(d)=bitlength(d), mu=Mobius(d), gamma=(5/6)^mu. Write rho=gamma Q_d/5^phi(d). Mobius expansion gives rho=prod_(f|d,f>1)(1+5^-f)^mu(d/f), so |ln rho|<=(5/4)5^-m and |rho-1|<(5/2)5^-m. For a leaf-only packet Q_d F=2^H 5^W, with F=prod_(p|Q_d)(1+1/p)<2, H,W nonnegative integers. Set Lambda=gamma 2^H 5^(W-phi(d))-1=rho F-1. It is nonzero by its multiplicative expression's nonzero 3-valuation. H,W and absolute W-phi(d) are <4d because 2^H5^W<2(5^d+1)<2^(4d). Matveev in Bugeaud-Mignotte-Siksek, Theorem 9.4, Annals of Math. 163 (2006), p.989, real field Q: with three positive rational bases 2,5,gamma, heights <=1,2,2 and exponent bound 4d, gives ln|Lambda|>-10^12(1+ln(4d)). Indeed 1.4*30^6*3^4.5*4<10^12, also if a zero exponent is omitted. Fresh primary page inspected. https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf . This local restriction was already proved in squarefree-order-budget M1; rederived here, not a new claim.

Let p_min be the smallest root. There are <4d roots because H<4d, so F-1<=2 sum 1/p<8d/p_min. Thus |Lambda|<5*5^-m+8d/p_min <=(8d+5)2^-min(m,log2 p_min). Comparing logarithms, using ln2>1/2, gives min(m,log2 p_min)<2*10^12(ell(d)+3)+2(ell(d)+4)<A(1+ell(d)), A=2^44. If p_min pure, d|2^(h-1)-1, hence ord_d(2)<=h-1<log2 p_min. If mixed, d|5^w-1 and ord_d(5)<=w<log2 p_min. Therefore every leaf-only squarefree packet obeys

    min(P^-(d),ord_d(2),ord_d(5)) < A(1+ell(d)).       (L)

No bound on packet size or leaf count is needed.

## 2. NEW: global radical bound by a prime-pair anchor

Let P=P^+(e), R=R5 number of nonleaf true roots of the five-source, D=ceil sqrt(2R). Build a graph on the distinct prime divisors of e, with an edge {q,r} iff Q_(qr) has a nonleaf true root. Distinct pairs have distinct disjoint packets; the graph has at most R edges.

Set C=150 A^2+30 A+1<2^96. If omega(e)<=D, the desired radical estimate is trivial. Otherwise among the D+1 largest prime divisors there is an anchor p0 of degree <=D: if each had degree >=D+1, the sum of all degrees would exceed 2R. Discard the primes larger than p0; their product costs at most P^D. Set x=log2 p0, T=A(1+2 ell(p0))<=5Ax.

Classify the remaining primes other than p0:
(i) q<=T. Their product is at most the product of all primes <=T, whose base-2 log is <4T (dyadic binomial coefficient proof: primes in (2^(k-1),2^k] divide binom(2^k,2^(k-1))<=2^(2^k), and sum over k).
(ii) neighbors of p0 in the graph. At most D, log cost <=Dx.
(iii) q>T, pair not an edge. Since q<p0 and ell(q*p0)<=2ell(p0), (L) forces ord_(q*p0)(b)<T for b=2 or5. Write r_b=ord_(p0)(b), M_b=floor(T/r_b). Then q divides one of b^(k r_b)-1, 1<=k<=M_b. Because b^r_b-1>=p0, r_b>=x/log2 b, hence M_b<=15A. The product of all such distinct q divides the product of those integers for both b. Its base-2 log is <=sum_b (log2 b) r_b M_b(M_b+1)/2 <= 2T(15A+1), since log2 10<4 and r_b M_b<=T. Empty lists cause no problem.

Include the anchor's own log x, use T<=5Ax. The base-2 log of the product of all retained primes is <=(1+D)x+4T+2T(15A+1)<=(C+D)x. Adding the discarded primes proves

    rad(e) <= P^(C+2 ceil sqrt(2R5)).                (R)

In fact R in this graph argument can be replaced by the number of nonleaf pair packets, rather than all R5. No analytic assumption on the distribution of orders or exponent primes. This gives a positive-power largest-prime bound for bounded multiplicities and bounded R5, removing the growing log-log factor of the earlier squarefree-order budget. The old local lemma, not the graph deduction, uses Matveev.

## 3. NEW consequences for the full exponent

For q^m||e put u_q=v_q(5^(q-1)-1). By exact order lifting ord_(q^j)(5)=ord_q(5) q^max(0,j-u_q). Previous mixed-leaf theorem ensures every leaf-only nonbase packet has at least one mixed leaf; for q^j its charge w satisfies w^2<q^j log_5 2. If j>=2u_q then w>=q^(j-u_q)>=q^(j/2), impossible. Thus every such layer is nonleaf and disjointness gives sum_q max(0,m_q-2u_q+1)<=R5. This bound is inherited (mixed-leaf-bound M4). With U=max u_q and C_R=C+2 ceil sqrt(2R5),

    e <= P^((2U-1) C_R+R5).

In particular R5=0 and U=1 forces squarefree e and P>=e^(1/C). The first-layer equality of Wieferich valuations from the preceding report is compatible; not needed in this proof.

Even without a bound on U, u_q log2 q < (q-1)log2 5. Because t/log2 t increases for t>=3, (R) gives sum_q q <= P/log2 P * log2 rad(e) <= C_R P. Therefore

    log2 e <= 2(log2 5) C_R P + R5 log2 P <= (5 C_R+R5)P.   (E2)

For fixed R5<=R0 this is an effective P>=c(R0)log2 e without any Wieferich valuation premise. E.g. if also P<=(log2 e)^theta with fixed 0<=theta<1, then log2 e <= (5 C_(R0)+R0)^(1/(1-theta)). This bounds e, not automatically a. R5 is not shown uniformly bounded and P itself can grow. No assertion of finiteness for all odd-e cases.

## 4. Conditional minimum-rank refinement: 1951 branch

Use the prior certified mandatory cores, source-free threshold 10^6 except3, exact supplier-rank r=I+4, and previous rank minimum conclusions. At rank 34 in 1951 branch, I=30, exactly two nonleaf true roots (both binary), a=2s with s prime, and D5 leaf-only. Moreover ALL nonleaf vertices >10^6 are those two: the earlier U0*(1+10^-6)^3<T estimate applies to any three nonleaves above threshold, not only true roots. Thus exactly 28 nonleaves in the prefix <=10^6. The prior q<=10^8 all-layer certificate yields e>10^8 because R5=0. With D5 leaf-only, all positive five-charges are distinct even mixed-leaf w satisfying w^2<e/2. Hence W(D5)<=e/8+sqrt(e/2)/2<e/4. X=e-W(D5)>3e/4, Y=floor(X log2 5), a>=Y. For a=2s with s prime>5, every ordinary binary true root has order 4s for 2 (order4 would imply p=5), so its label >=4s+1=2a+1>3*10^8. Their combined abundance factor is at most (300000001/300000000)^2.

Enumerate the prefix of the ordinary forest excluding 3 with EXACTLY 28 nonleaves, all vertices <=10^6. Each candidate root p has its unique downward complete ordinary tree, recursively factored, with all ordinary children once, respecting the forced locks from the 32 mandatory labels and avoiding487. Components are disjoint iff their leaf masks are disjoint; any component intersecting a mandatory tree in a leaf must include the mandatory vertex. Sum of nonleaf counts and product of abundance factors is tracked exactly. To upper bound ALL high leaf factors, take all smooth p=2^h5^w-1>10^6, 1<=h<=40,0<=w<=25,h+w odd, reject only proper prime factors <=10000, and multiply their factors by 1/(1-eta), eta=2*(5/(4*2^40)+1/(4*5^25)) (geometric union bound for omitted exponent pairs). Combined with the two high-root cap this covers every possible high tail without limiting actual leaves. Require prefix abundance <3/2 and prefix times upper cap >=T=3/[2(1+2^-38)(1+5^-41)]. Dynamic programming obtains a rigorous max completion value for a remaining leaf mask and exact remaining nonleaf budget, pruning only if impossible. Two independent SPF vs Eratosthenes/trial factorization, least vs greatest leaf traversal agree on 39 distinct surviving root tuples, SHA256 5f947123dc60eb4c4121398ea649de1e192bb3c107e205ee8bb9e148bf30526c. Both give 103 eligible rooted trees, 24 potential low leaves, 84 allowed component options, 13 mandatory leaves, 116 screened high leaf factors. The 39 configurations are necessary possibilities, not solutions.

Intersection beyond the 32 input labels: 12703,12799,15607,15991,16381,20023,20479,24979,31249,49999,51199. Six of those are nonleaves (12703,15607,15991,16381,20023,24979). Therefore a hypothetical rank-34 solution has these 43 labels, at least 25 fixed nonleaves in the low prefix, just three additional nonleaves in the prefix and the two large binary nonleaf roots. Claim is relative to the specified input core, not historical novelty of each label. No exclusion of the 39 survivors. Exploratory 487 minimum-rank enumeration was interrupted; higher-leaf subset continuation also not closed. No extrapolation from interrupted enumeration.

## 5. Verification and limits

anchor_check.py ran twice with byte-identical output: exact constants PASS, anchor_cases 111, trivial_cases 143, good_large_neighbors 6. Synthetic graph tests with small substitute constants and actual modular orders, not H2 witnesses. minrank_prefix.py: both independent enumerations actually executed and agree; output as above. SPF traversal nodes 700/gap391/overshoot22; independent traversal nodes4780/gap3597/overshoot62. All computations use integer/Fraction arithmetic. Previous core, source-free, rank and 10^8 certificate hypotheses were not rebuilt end-to-end. Lean/Lake unavailable locally; no new Lean/kernel/axiom/official checker or accepted solution. No full-tree/lease/priority audit. Neither official child, original H2 nor #1052 solved; no universal bounds on R5,L,K,a,e. Even-e/sibling 8|e not treated by the new odd-e deductions. No progress percentage. Sources: original https://www.erdosproblems.com/1052 ; exact official R2 reduction https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean ; cited prior reports above; Matveev source section 1.
