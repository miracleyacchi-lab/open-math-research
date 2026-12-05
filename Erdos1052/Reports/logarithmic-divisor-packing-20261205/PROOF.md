# Logarithmic divisor packing via disjoint smooth leaves (2026-12-05 JST)

M: mathematical proof using the cited Matveev theorem. C: finite exact regressions. O: H2 and #1052 open. Start ledger 45f0e488b70971ffa5bfdd78adf9e7b92a0b1a07. Reviewed all-divisor-power-charge proof blob 80f51955e6985e2e2d34158454e6252b2ec94953, low-transfer-cone d6545b778e31142ecd292bb36a2eeafc1de96ceb, leaf-packet-attribution 53a537a06ec0ec921fb040b76d4e6bf9c69db0f3, stable-source-cores be7e7f6585e43989c027c27a02ad9328917d2ec1, weighted-forest-alphabet 390d0e073bf6ae19d4dfa6351c71ed7bbe026b6f and unsigned-packet-cover proof. Not exhaustive archival reproof or literature-wide novelty claim. No extra parity or H2 congruence conditions needed in the final theorem.

## 1. Exact setting

E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, positive integers a,e, distinct ordinary primes outside {2,5}. Ordinary valuation one gives intrinsic disjoint complete downward forests D2,D5 of the two sources. Every ordinary child of p is smaller than p; every ordinary prime in P is supplied exactly once. For a forest S write F(S)=prod(1+1/p). Then F(P)<2. Define X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Cancellation gives (1+2^-a)F(D2)=5^X/2^Y and (1+5^-e)F(D5)=2^(Y+1)/5^X. Both exceed 1. Hence X>=1, Y=floor(X log2 5)<=a, X<=e, Y+1<=3X+1.

For beta=2 or5, gamma the other base, let n=a or e, n=b*u, b=2^v2(n), u odd. Cyclotomic packets Q_d=Phi_(2d)(beta^b), d|u, partition the source. Their ordinary root forests are pairwise disjoint by unique supply. For any group of packets Q, with complete forest S, exact cancellation gives Q F(S)=beta^H gamma^W where H,W include the respective direct base valuations in Q and all successor valuations in S. W is nonnegative, with total across groups X for beta2 and Y+1 for beta5. Every nonempty five-source group has W>=1: its Q>1, coprime to5, so has a direct factor2 or ordinary root with an even successor. Grouped Q will always be a positive integer >1.

## 2. Adjustable high-base grouping, no cutoff on n

For ANY divisor d0|u, write u=prod q^j, d0=prod q^k, 0<=k<=j (k=0 allowed). Partition each exponent axis 0,...,j into the cell {0,...,k} and singletons i>k. Tensor-product these partitions. For each resulting group put A=prod q^k on low cells times prod q^(i-1) on singleton axes; R=prod q on singleton axes (squarefree). Applying the identities
prod_(i=0..k) Phi_(2d q^i)(x)=Phi_(2d)(x^(q^k)),
Phi_(2d q^i)(x)=Phi_(2d q)(x^(q^(i-1))) (i>=1),
valid q odd, q not dividing d, proves exact group product Q=Phi_(2R)(beta^(bA)). The identities follow from odd-divisor factorization or Mobius inversion. Thus effective base exponent m=bA>=d0, degree D=m*phi(R); each group has <=tau(d0) packets. Number G=prod(q axes)(j-k+1) satisfies tau(u)<=tau(d0)*G.

For any integer M>=4, if u>=M one can select d0>=M dividing u with tau(d0)<=C_eps M^eps for every fixed eps>0. If some prime q|u is >=M, use d0=q. Otherwise multiply prime factors with repetitions until first crossing M, giving M<=d0<M^2. Elementary tau(d)<=C_delta d^delta: for p>=2^(1/delta), v+1<=2^v<=p^(delta v); for finitely many smaller p, use (v+1)p^(-delta v)<=(1-p^-delta)^(-2). Choose delta=eps/2 and enlarge constant to at least2. Concrete choice eps=1/2: for odd d, tau(d)<=25^5 d^(1/4), since p>=17 cost <=1 and p in {3,5,7,11,13} cost <25 (3^-1/4<4/5). Then tau(d0)<=25^5 sqrt(M). The case u<M is trivial tau(u)<M.

## 3. Common high-base gap and leaf witnesses

Set B=4X+4, l=bitlength(B), K=2^32, M=K(l+2)+4, g=2^(4-M), J=2M(M+1), L=ceil(log_3 M).
For m>=M, x=beta^-m, normalized f=Q/beta^D=prod_(v|R)(1+x^v)^mu(R/v). Since sum odd powers x/(1-x^2) and x<=1/128, the product bounds 1-s<=f<=1/(1-s) give |f-1|<2x<=g/8. Also f>1 when mu(R)=+1: the leading 1+x dominates the tail of absolute terms x^3/(1-x^2); f>=(1+x)(1-x^3/(1-x^2))>1. For mu(R)=-1, f<1 by analogous bound (1+x)^-1/(1-x^3/(1-x^2))<1.

T=fF=gamma^W/beta^z, z=D-H, lies in (1/2,3). If W>0, z>=0 (negative z gives T>=10), and z<=3W for beta2 or z<=W for beta5. In both cases max(W,z)<=B, and T!=1 by unique factorization. Matveev (2000, DOI 10.1070/IM2000v064n06ABEH000314; Bravo-Herrera, Mathematica Bohemica 145 (2020), p.24 Theorem 3, DOI 10.21136/MB.2018.0015-18, PDF p.7 image checked) with field degree1, two bases2,5, A1=1,A2=2 yields |T-1|>(4B)^(-K)>=g. The constant 1.4*30^5*2^4.5*2<K; z=0 trivial. Since T>=f>1-g/8, necessarily T>1+g. Therefore F-1>(7g/8)/(1+g/8)>g/2.

Partition complete forest S into disjoint ascending paths, selecting one child per internal vertex. For a path starting at leaf ell, each next label p'>=2p-1 and telescoping gives path abundance <=(ell+1)/(ell-1) (cross-multiply (1+1/p)(p'+1)/(p'-1)<=(p+1)/(p-1)). Every leaf has ell+1=2^h5^w, h>=1,w>=0, pairs distinct. If all leaves have ell+1>2^(2M), their sum s=sum 2/(ell+1) <=(5/2)(2M+1)2^(-2M): for each h<=2M use a geometric tail in w, and h>2M sum both geometric series. This is <g/4 for M>=4 (5(2M+1)<2^(M+3), by induction). Consequently F<=1/(1-s), F-1<g/2, contradiction. Each high-base positive-W group therefore has a leaf with 2^h5^w<=2^(2M). Necessarily 1<=h<=2M, 0<=w<=M, giving at most J different leaves across all disjoint groups in ONE actual solution. No assumption about root size, depth, number of ordinary primes, or cross-solution attribution.

## 4. Five source: all e and a

Use section2 with d0>=M unless u<M. Every group has W>=1, so G<=J. Therefore tau(e_odd)<=C_eps M^eps J=O_eps((log(X+2))^(2+eps)). Concrete tau(e_odd)<=25^5 sqrt(M) J, including u<M. This strengthens the prior all-divisor power-charge estimates by adaptive many-axis grouping and distinct-leaf counting; the earlier one-axis packing and individual witness were inputs.

## 5. Binary prime-power multiplicities, all parities

For a binary prime-power layer q odd prime, Q=(2^(mq)+1)/(2^m+1), m=b*q^(i-1)>=7, f=(1+x^q)/(1+x), x=2^-m. If W=0 then fF is a power of 2 in (1/2,2), hence =1. In particular 1/(1-x+x^2)<=F<1/(1-x). Every label p>2^m-1, all pure leaves are Mersenne primes 2^h-1 with prime h>m; no 3 or label -1 mod3 can occur. All pure dyadic row heights odd. If m odd, all h>=m+2 odd, leaf weights sum <=2x/3, giving F<=1/(1-2x/3)<1/(1-x+x^2), contradiction. If m even, absence of leaf L0=2^(m+1)-1 similarly gives sum<=x/3 and contradiction. With L0 present, if it has no parent or first effective multiplier >=8, select its path via that parent; its contribution <=1/(1-5x/8), other paths <=1/(1-x/3). Their product <1/(1-x+x^2), since denominator difference (x-19x^2)/24>0. A pure first parent not multiplier2 has effective multiplier>=8 by odd heights and any extra ordinary sibling >=7. Thus pure requires both prime L0 and prime 2L0-1=2^(m+2)-3. In particular charge forced when m=2 mod3, 4 mod5, or 6 mod10, all m>=7. This rederives earlier unsigned-packet arithmetic without needing 8 not dividing e, since f<1 for prime-power layers.

For q=3 all m>=7 charge: if pure, m even, H=2m and one leaf (each h>=m+1). Forest is a single unary path rooted at Q=2^(2m)-2^m+1, itself prime. Comparing its affine expansion from leaf 2^(m+1)-1 to Q, internal total height m-1 and binary intercept 2^(m-1)-1 force every internal multiplier2 by uniqueness of binary expansion. All labels 1+2^(j+1)(2^m-1), 0<=j<=m-1, must be prime. If 5 divides m, Q has proper factor z^2-z+1 for z=2^(m/5), by reduction modulo that quadratic. Otherwise m>=10 even gives 10 not dividing m; ord_11(2)=10 yields a composite label among first10, all >11. m=8 has composite leaf511.

For b=1, all m>=7 odd charge as above. For b=2, m=2s,s odd>=5. Define A_s^eps=2^s+eps*2^((s+1)/2)+1, their product=2^(2s)+1, coprime. For q odd, A_s^eps divides A_(qs)^(eps*chi(q)), chi=+1 on q=1,7 mod8 and -1 on3,5. Check x^2=-1, x+1=-eps*v, x=2^s,v=2^((s+1)/2), modulo A_s^eps, on four residues. Thus Q splits into two genuine integer quotients with disjoint ordinary forests under W=0. Both quotients normalized by 2^((q-1)s) are ratios of 1+eps*y+y^2/2, y=2^(-(s-1)/2). Minus denominator gives ratio>1 because new y strictly smaller, other ratio>1/2 (y<=1/4). If both zero-W, their normalized abundances are dyadic powers, >=2 and >=1, contradicting fF<2. All b2 high layers charged.

For b=2^k,k>=2 (including k=2), q3 already handled. For k odd and q!=3, every even i-1 gives m=2 mod3. For k even and q!=5, every even i-1 gives m mod5 either1 or4, hence 6 mod10 or4 mod5. For k even and q5, every odd i-1 gives m=2 mod3. Thus among high layers no two consecutive are pure, for every b. This is independent of the original H2 restrictions.

For each prime exponent multiplicity j=v_q(u), at most L=ceil(log_3 M) initial layers have m<M; of remaining at least floor((j-L)/2) are charged if j>L. Their forests disjoint and section3 gives at most J high charged layers. Therefore j<=2J+L+1 for every q. No bound on q or b.

## 6. Binary source: arbitrary a,e; charge-zero exceptional group handled

Use section2. When R has even number of primes, f>1. If W=0 in such group, fF is a dyadic power >1 and <3, hence =2. Its abundance F=2/f>2/(1+2*2^-M)>sqrt(2), so at most ONE such group in one actual forest because total F(P)<2. All other positive-leading high groups have W>0 and consume a distinct section3 leaf. Thus <=J+1 positive-leading groups. This argument removes the e parity restriction needed for some older no-carry estimates.

If G=1 trivial. Otherwise select an axis with j-k>=1. For every choice of other axes, pair its low cell {0,...,k} and first high singleton k+1. These have same A and differ in R by one prime, so exactly one positive leading sign. Disjoint pairing gives G/(j-k+1) positive-leading groups. Hence G<=(J+1)(j-k+1)<=(J+1)(2J+L+2). Therefore
tau(a_odd)<=C_eps M^eps (J+1)(2J+L+2)=O_eps((log(X+2))^(4+eps)).
Concrete bound tau(a_odd)<=25^5 sqrt(M)(J+1)(2J+L+2). Both bounds include u<M. In particular omega of either odd exponent part is O(log log(X+3)), and every odd prime multiplicity in binary exponent is O(log^2(X+2)). Bounds hold for arbitrary exact E, not just H2.

## 7. Status and limitations

X<=e and X<=a, so the five divisor bound also applies with log(min(a,e)+2); likewise binary. These are uniform restrictions on all exponents, not absolute upper bounds on them: a large odd prime has only two divisors. Bounded and unbounded X escapes with small divisor counts, unbounded dyadic part and large exponent primes remain. No claim of complete proof or progress-percentage increase. Original #1052 remains open (erdosproblems.com/1052). No old-repository change, official checker/submission or assignment operation. Lean/Lake/elan absent in local environment; no K or axiom audit. Finite regressions are separate from the paper proof and do not verify Matveev itself.
