# Cross-core cyclotomic multiplicity bounds (2026-12-11 JST)

Status M/C/O: mathematical proof, executed exact finite regressions, original Erdős 1052 and assigned H2 open. Scope: exact single-five balance E with odd e>1; the original H2 also contains even e and is not changed. R5 counts nonleaf true five-source roots, not official K. Read ledger blob 161ae744f413b036d8c195ed3d247c83d292b464, previous second-order-multiplicity-bound blob 0baeed4470fc9b4b59c31b8c1ae748d6f066b626, mixed-leaf-bound-20261203, previous prime-power-pair-anchor, workflow. The new method compares distinct fixed cofactor cores rather than second moments within one prime-power sequence. Credit prior mixed-leaf necessity, order lifting, variable-precision linearization, and smallest-root Matveev lemma. Public root remains open (https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052); current deep-node pages inaccessible. Exact R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 from prior successful read retained; prior live fetch returned 429. No exhaustive archive, competition, lease, or worldwide priority audit.

## 1. Exact setup and theorem

E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, P distinct odd primes outside 5. Since 3 divides the odd-e source it exhausts the ordinary 3 budget, e is coprime to 3, and all other ordinary labels are 1 mod 3. For every prime q|e, (5^q+1)/6=q mod3 and its factors are 1 mod3, so q=1 mod6. Distinct nonbase odd divisor packets Q_d=Phi_(2d)(5), d>1|e, have disjoint ordinary roots p, each with exact order ord_p(5)=2d; smaller order would duplicate an ordinary supply. A good packet means all its roots are leaves. R5 counts all nonleaf true five-source roots.

Fix odd v>1 dividing e, a prime q not dividing v, and m>=1 with q^m|e. Let t=tau(v) and R=R_v(q) count bad packets d=c q^j with c|v and 1<=j<=m. Then R<=R5. NEW: for q sufficiently large effectively in v,
 m<=2+7R/t.
At fixed R5<=B and q sufficiently large effectively in v,B,
 m<=1+floor(2R/t)+2floor(R/t)<=1+4R/t.
Moreover if R<t-1, then for q sufficiently large effectively in v alone, m=1. No assumed bounds on Wieferich valuations or forest sizes. R5 itself not bounded. Different external primes q not dividing v give disjoint packet collections. Thus with R5<=B, sum_{q sufficiently large,q not dividing v,q|e}(v_q(e)-1)<=4R5/t, and the number of such repeated primes is <=R5/(t-1). If t>B+1, every such large prime is simple.

## 2. Uniform real estimates and protected distinct derivatives

For c|v put P_c(X)=Phi_(2c)(X), D_c=5 P'_c(5)/P_c(5)>0, a positive rational (logarithmic derivative over unit-circle roots has positive real part). For q not dividing c,
 Q_(cq^j)=P_c(5^(q^j))/P_c(5^(q^(j-1))).
This is the standard cyclotomic prime-power factor identity, also follows by comparing Mobius products. Put d_j=q^j, delta_j=d_j(1-1/q), lambda=log_2 5. For a good packet, its pure leaves p=2^h-1 have h odd prime>=3 and mixed leaves p=2*5^w-1 have positive even w, by exact root order, QR5, and mod3 (nonbase packet excludes 3). Write H=sum pure h, k=number pure, l=number mixed, A_(c,j)=H-k, W_(c,j)=sum mixed w, B_(c,j)=D_c delta_j-2W_(c,j), a rational with fixed denominator dividing that of D_c.

Each mixed root satisfies d=c d_j |5^w-1 and lambda w^2<d (write d=kw+r, 0<=r<w, then p|2^k+5^r and 2^k>5^w). Thus all its w are distinct multiples of ell=lcm(2,ord_d(5))>=log_5(d+1). Summing multiples below sqrt(d/lambda) gives W<=d/(2log_2(d+1))+sqrt(d/lambda)/2. Uniformly W/d_j ->0 as q->infinity, independently of j>=1 and c|v. Cyclotomic normalization by the Mobius product gives log Q_d=phi(d) log5+O(1) (absolute natural-log error <=sum_{n>=1}5^-n=1/4). Exact leaf cancellation Q_d F=2^(H+l)5^W with 1<F<2 implies H=O_v(d_j); distinct h and w give k+l=O_v(sqrt(d_j)). Hence uniformly in j>=1,
 A_(c,j)/q^j -> lambda phi(c),
 B_(c,j)/q^j -> D_c.
The errors are effectively O_v(1/log q+1/sqrt q). No external irrationality measure needed for these limits.

For distinct c,c'|v the normalized derivatives D_c/phi(c) and D_c'/phi(c') differ. Choose the larger c>c'. Its packet P_c(5)>1 has an odd ordinary prime p of exact order 2c, so p>2c, p does not divide 2c or 5. Since X^(2c)-1 is separable mod p and P_c divides it, P'_c(5) is a p-unit. Thus D_c/phi(c) has negative p-valuation. The smaller P_c'(5) (here P_c' denotes the polynomial indexed by c', not differentiation) has no p factor by unique supply (including P_1(5)=6), and phi(c')<p; hence D_c'/phi(c') has nonnegative p-valuation. This proves distinctness. For fixed v that cannot occur in E, theorem vacuous; admissible v guarantees distinctness by this proof. All thresholds below can be constructed from the finite list of polynomials, rational numbers and elementary bounds. If computed ratios coincide, v cannot divide any actual e.

## 3. Variable-precision comparison

Let u_b=v_q(b^(q-1)-1), gamma_b=b^(q-1)-1 for b=2,5, u=min(u_2,u_5), Delta=abs(u_2-u_5), U=max(u_2,u_5). Take q coprime to all P_c(5), which holds for q sufficiently large in v. Congruences of rationals always use denominators prime to q. For each root 2b^z-1, z=h-1 or w, q^j|b^z-1. LTE gives v_q(b^z-1)=u_b+v_q(z)>=max(u_b,j). Expanding (b^z)^(q-1)=(1+gamma_b)^z modulo q^(u_b+j) yields
 (q-1)(b^z-1) = z gamma_b mod q^(u_b+j).
Indeed all terms after the first on the left have valuation >=2max(u_b,j). On the right v_q(binomial(z,k))>=v_q(z)-v_q(k), and (k-2)u_b>=v_q(k) for k>=2,q odd, so all quadratic and later terms vanish. The weaker comparison modulo q^(2u) also holds since u<=u_b.

Put y=5^(q^(j-1)), x=y^q; y=5 mod q^u5 and y^(q-1)-1=q^(j-1) gamma_5 mod q^(u_5+j) by binomial expansion. Taylor expansion of the integer polynomial P_c at y, using q-unit P_c(y), gives
 (q-1)(Q_(cq^j)-1)=D_c delta_j gamma_5 mod q^(u_5+j).
Indeed x-y has valuation u_5+j-1; the quadratic error has valuation >=u_5+j, and yP'_c(y)/P_c(y) differs from D_c by a multiple of q^u5. Same calculation modulo q^(2u) holds directly. Multiplying the leaf rows and comparing first-order terms, f_b=gamma_b/q^u, yields
 2 A_(c,j) f_2 = B_(c,j) f_5 mod q^u. (I)
At least one f_b is a q-unit.

NEW mismatch for fixed core: every j<=Delta is bad for every c|v once q is sufficiently large. If u5-u2>=j, Q and all mixed rows are 1 mod q^(u2+j), so the variable-precision pure comparison forces q^j|A_(c,j). This contradicts the uniform real limit lambda phi(c), irrational. If u2-u5>=j, pure factors vanish at precision q^(u5+j), and comparison forces q^j|s B_(c,j) where D_c=r/s>0 is reduced. Equivalently 2sW = -r q^(j-1) mod q^j. For q>2r the least residue on the right exceeds q^j/2, whereas 0<=2sW<q^j/2 uniformly for large q. Contradiction. Thus if any good layer exists, Delta is smaller than its index.

## 4. Cross-core first-order rigidity (new)

Suppose good packets at indices (c,j),(c',k), c!=c'. Eliminate either unit in (I). For a fixed common denominator L of all D_c, the integer
 N=L(A_(c,j) B_(c',k) - A_(c',k) B_(c,j))
is divisible by q^u. By the uniform estimates,
 N/q^(j+k) -> L lambda (phi(c)D_c' - phi(c')D_c)
uniformly in j,k, an irrational number by distinct normalized derivatives. For sufficiently large q, the normalized integer cannot be an integer (take an open interval around the fixed irrational limit avoiding Z). Hence u<j+k. The threshold is effective: the finite nonzero rational coefficient times log_2 5 can be approximated by exact comparisons of powers of 2 and 5 until a rational isolating interval excludes every integer. Together with explicit error bounds from section 2 this gives Q(v). No higher-order expansion needed for distinct cores, and no bounded u hypothesis.

## 5. Counting and strengthened late-layer exclusion

At most one column c with any good packet implies R>=(t-1)m, which gives all stated bounds. Otherwise choose smallest first-good index j, then smallest first-good index k among the other columns, so j<=k. There are at least j-1+(t-1)(k-1) bad packets. Consequently t(j+k-2)<=2R and t(j-1)<=R. Section 4 gives u<=j+k-1<=1+floor(2R/t); section 3 gives Delta<=j-1<=floor(R/t). Thus
 U<=1+floor(2R/t)+floor(R/t).
Every good packet has a mixed leaf by the earlier all-odd-divisor mixed-leaf theorem (mixed-leaf-bound-20261203 M2/M3, exact v2(Q_d-1)=1+v2(phi(d)); all-pure leaves contradict it). If j>=2u5+1, order lifting forces w>=q^(j-u5) and w^2>=q^(j+1)>c q^j for q>v, contradicting lambda w^2<cq^j. Thus R>=t max(0,m-2u5), giving m<=2+7R/t.

To strengthen when R5<=B, use the earlier nonsquarefree smallest-root lemma with absolute effective C=2^45: for good odd d>1 with s=d/rad(d)>1,
 min(s,log_2 pmin)<=C(1+log_2 d).
Recalled proof: f=Phi_(2d)(5)/5^phi(d) satisfies |f-1|< (5/2)5^-s by Mobius product; exact Q_d F=2^H5^W (here H is total dyadic charge), Lambda=2^H 5^(W-phi(d))-1=f F-1 is nonzero by H>0. H,W,|W-phi(d)|<4d, F-1<8d/pmin. Matveev's two-logarithm lower bound (Bugeaud-Mignotte-Siksek, Annals 163 (2006), Theorem 9.4 p989, page image rechecked, https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf) yields the stated safe constant upon comparison; two positive rational bases 2,5, heights 1,2. This is inherited, not new analytic theorem.
For j>U, s>=q^(j-1) and every root height z>=ord_(q^j)(b)>=q^(j-U), hence log_2 pmin>=q^(j-U). Choose q>C(1+log_2 v+(U+1)log_2 q); the resulting inequality q^(j-U)>C(1+log_2(cq^j)) persists for all j>U because exponential grows faster than linear. For R5<=B, U<=1+floor(2B/t)+floor(B/t), so this threshold is effective in v,B. Contradiction to smallest-root lemma: every j>U is bad. Therefore m<=U+floor(R/t)<=1+floor(2R/t)+2floor(R/t).

If R<t-1, at least two columns have good first layers, so u<=1, Delta=0 and U=1. The same Matveev cutoff with U=1 depends only on v. All j>=2 in every column bad, so R>=t(m-1); since R<t-1, m=1. For distinct external primes q not dividing v, the packets cq^j are all different and disjoint. Summing R_v(q)<=R5 proves the stated aggregate bounds. New results do not bound v itself or q or R5 absolutely, and cannot close original H2. Even-e and general moving repeated bases not newly treated.

## 6. Actual finite regression and limits

Local Python+SymPy exact run twice with byte-identical output: row linearizations 1764, variable-precision source 812, first-order source 812, protected ratio and derivative controls 36 each, 29724 combinatorial markings (27087 with two columns), late-layer controls 12824, strong layer controls 3485, threshold monotonicity 2520. The row and source controls use modular powers and exact rational derivatives (including ordinary and Wieferich test primes). Synthetic markings are not actual UPN solutions; no numerical test proves a universal theorem. No Lean or official checker/submission, no official node closed. Distinct compact report avoids rewriting the giant ledger; actual storage guard on Git checkout not run. No new a/e absolute bound, no progress percentage. Main remaining barriers are R5 unbounded and escaping simple primes even at fixed R5.
