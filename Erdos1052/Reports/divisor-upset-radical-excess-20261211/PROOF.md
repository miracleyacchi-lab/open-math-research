# Divisor-upset counting and logarithmic radical excess

2026-12-11 JST. Status M/C/O: paper deductions and executed finite arithmetic regressions; original H2 and #1052 remain open. Odd e, exact single-five balance E. R5 counts nonleaf true five-source roots, not official K. Read ledger blob 161ae744f413b036d8c195ed3d247c83d292b464, cross-core-multiplicity-20261211 blob cd65064f2b2637941b589df09c1603375902e3f5, second-order-multiplicity-bound-20261211 blob 0baeed4470fc9b4b59c31b8c1ae748d6f066b626, and targeted older ledger sections. Credit previous smallest-root Matveev lemma, pair anchors, second-order multiplicity bound. New: all-divisor anchor inequality, logarithmic radical-excess bound at fixed R5 and sufficiently large tau(e), exponential rather than quadratic block-count obstruction, sharper largest-prime exponent. Root page https://lefttosolve.com/p/Erdos1052.erdos_1052 retrieved as open; deep assigned page inaccessible. Exact prior R2 definition retained; no fresh claim of full competing tree/lease/notes or historical priority audit.

## 1. Setup and inherited smallest-root bound, rederived

E=(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, distinct ordinary odd primes P excluding5, e odd>1. The ordinary prime3 occurs only as the root of the base five packet6; LTE gives 3 not dividing e. Every other ordinary prime is 1 mod3, so (5^q+1)/6=q mod3 implies each exponent prime q|e is 1 mod6. Hence gcd(e,30)=1. For d>1|e, Q_d=Phi_(2d)(5) is odd, >1, squarefree by ordinary supply, and its prime factors have exact order ord_p(5)=2d (a smaller order would duplicate an earlier packet). The packets are disjoint. Good means all its true roots are leaves; every bad packet consumes a distinct nonleaf true root, so total bad packets<=R5.

For good d, all p|Q_d are p=2^h-1 or p=2*5^w-1 with w>0 even, because a mixed p=-1 mod5 gives (5/p)=1 and even order forces h=1, and mod3 forces w even. Thus d divides 2^(h-1)-1 or 5^w-1, respectively. Write S(d)=d/rad(d). Put s(d)=S(d) for nonsquarefree d, P^-(d) otherwise. Set C=2^45. Inherited bound:
  min(s(d),log2 p_min)<=C(1+log2 d). (L)
Indeed f=Q_d/5^phi(d) is the Mobius product of (1+5^-k)^mu(d/k). Multiply f by gamma=1 for nonsquarefree d or gamma=(5/6)^mu(d) for squarefree d to remove the initial factor at k=1. Then |gamma f-1|<(5/2)5^-s by the geometric tail for logarithms. With F=prod_{p|Q_d}(1+1/p)<2 and Q_d F=2^H5^W, H>0, Lambda=gamma 2^H5^(W-phi(d))-1 is nonzero by 2-valuation if gamma=1 and 3-valuation otherwise. H,W,|W-phi(d)|<4d. Real rational specialization of Matveev (Bugeaud-Mignotte-Siksek, Annals 163 (2006), Theorem 9.4 p989, https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf , page image checked this turn): log|Lambda|>-10^12(1+ln(4d)) for at most3 bases of heights<=1,2,2. Also F-1<=2 sum 1/p<8d/p_min. Therefore |Lambda|<5*5^-s+8d/p_min<=(8d+5)2^-min(s,log2 p_min). Comparison proves (L) with safe C. This is the earlier method, not a new logarithmic-form theorem.

## 2. All-divisor anchor inequality (new)

For any n|e, n>1, put T_n=C(1+log2 n). For A>1 dividing n, let E_A(n) be all d with A|d|n and s(d)>T_n. A good such d has log2 p_min<=T_n by (L). In the pure case h-1 is a positive multiple of ord_A(2), at most T_n; in the mixed case w is a positive multiple of ord_A(5), at most T_n/log2(5). Since ord_A(b)>log_b A, the combined number of candidate labels is <=2T_n/log2 A. (This improves the previous coarse count by measuring mixed heights in bits.) Each actual label determines exactly one d=ord_p(5)/2. All other members are bad, so
  |E_A(n)| <= R5 + 2T_n/log2 A. (A)
The same argument can use the number of bad packets in this particular subcollection rather than R5. No assumed bound on R5, n, number of primes, or multiplicities. In particular if q^j|n, j>=2, q^(j-1)>T_n, then every multiple of q^j dividing n is eligible:
  R5 >= tau(n/q^j) - 2T_n/(j log2 q).
This uses the whole divisor lattice, not just prime pairs or a fixed multiplier core.

## 3. Exponential block bound, independent of bounded multiplicity

Choose r distinct exponent primes, product n squarefree, all larger than T_n. Every nontrivial divisor is eligible. With largest anchor P, 2^(r-1) divisors contain P. Also T_n/log2 P<=C(r+1). Therefore
  R5 >= 2^(r-1) - 2C(r+1). (B)
This improves the quadratic pair count for an arbitrary large-prime block.

For fixed R5<=B, let k=ceil(log2(B+1)), r0=52+k. For every z>=7 there are at most r0 distinct primes of e in (f_B(z),z], f_B(z)=C(1+(r0+1)log2 z): otherwise choose r=r0+1 of them, so all exceed T_n and 2^(r-1)>B+2C(r+1). The last inequality follows at k=0 from 64>54 and for increasing k by doubling (B<=2^k-1). A safe Z_B with f_B(z)<sqrt z for all z>Z_B is effective. Partition primes into disjoint shells z0=P^+(e), z_(i+1)=f_B(z_i), stopping below Z_B. Each shell contains at most r0 primes. Subsequent logarithms decrease by at least half, so
  log2 rad(e) <= r0 log2 P + O_B(log2 log2 P +1),
  omega(e)=O_B(log2 log2 P+1).
The first shell alone costs <=r0 log2 P; all later shells cost <=2r0 log2 f_B(P) plus a fixed finite small-prime contribution. This is sharper than the previous huge polynomial radical exponent; the new asymptotic coefficient is O(log(B+2)). No claim the constants for small P are small.

Inherit second-order-multiplicity-bound (proof reviewed, not newly Lean verified):
  m_q=v_q(e)<=13R(q)+13, sum_q R(q)<=R5.
It follows that log2 e<=13 log2 rad(e)+13B log2 P. Consequently for fixed B and sufficiently large P,
  log2 e <= D_B log2 P, D_B=13(r0+B)+1.
All thresholds effective relative to the inherited proof. If e diverges at fixed B then P diverges, since multiplicities are uniformly bounded. This derives a substantially improved positive-power lower bound on P without using the earlier enormous C_rad.

## 4. Divisor-upset inequality and eventual logarithmic radical excess (new)

Write T=T_e, P=P^+(e), S=S(e)=e/rad(e), H=# {d|e:S(d)>T}. The map d -> lcm(d,P) preserves S(d) (it only changes the P exponent from0 to1), maps into eligible divisors containing P, and has fibers of size<=2. Hence (A) gives
  H <= 2(R5+2T/log2 P). (U)
For fixed B and sufficiently large e, section3 gives H<=M_B=2(B+4C D_B).

Two general combinatorial consequences (no asymptotics assumed):
* If S>T, every divisor obtained from e by deleting an arbitrary subset of its simple primes remains in the upset. Thus H>=2^(number of simple primes).
* If S>T and r=omega(e)>H, at most H-1 primes can have e/q in the upset. Such primes include every simple prime and every repeated q<S/T. At least r-H+1 other primes are repeated and >=S/T; each contributes a factor q to S. Therefore S>=(S/T)^(r-H+1), equivalently
  S <= T^(1+1/(r-H)).
In particular this proves the initial asymptotic S<=(log e)^(1+o(1)) at fixed R5 and tau(e)->infinity (r->infinity by uniform multiplicities).

In fact S<=T eventually, by an independent bound on repeated axes. If U is the largest repeated prime power q^m, m>=2, and U>=2^106, then for every other repeated base r and j=1,...,m_r the divisor U r^j has s(U r^j)>=(U/q)>=sqrt U>C(1+2log2 U). The last inequality holds from U>=2^106, as checked by integer dyadic bounds; U r^j<=U^2. Apply the proof of (A) with anchor U and threshold C(1+2log2 U) (or n=U times the indicated other power with the same uniform witness cutoff across the collection). At most 6C such packets are good altogether, and <=B bad. Hence at most 1+3C+ceil(B/2) repeated bases. If U<2^106, all repeated bases are <=2^53. Thus repeated-base count is at most
  J_B=max(2^53,1+3C+ceil(B/2)).
This rederives the earlier repeated-axis observation with a safe explicit cutoff. At fixed B, uniform multiplicities<=13B+13 then show: if S>T and e large, the number of simple primes is <=floor(log2 M_B), the number of repeated primes is <=J_B, and hence
  tau(e) <= 2^floor(log2 M_B) * (13B+14)^J_B.
So for every fixed B there is a finite effective tau threshold (enlarge to cover finitely many small e) beyond which **S(e)<=C(1+log2 e)**. This is stronger than the initial asymptotic claim, not merely S<=e^delta. All repeated primes are then <=T. Constants are enormous; this is not an absolute e or a bound.

## 5. Residual shape

At fixed R5<=B and tau(e)->infinity, write e=v*u where v is the product of primes >T_e, all simple by section4. The large block has <=r0 primes. By the shell bound omega(e)=O_B(loglog e), the bounded multiplicities and q<=T_e for all q|u give
  log u=O_B((loglog e)^2), hence u=e^o(1).
Also log e=log rad(e)+O(loglog e), so
  limsup log e/log P <= r0,
along such escaping families. This leaves a bounded number of very large simple primes and a possibly unbounded much smaller cofactor; neither is proved finite. In particular this analysis does not exclude squarefree e, unbounded R5, bounded-divisor-count large-prime regimes, or bounded e with a escaping. The official R2 children and original conjecture are not proved. The argument concerns odd e; the previously established even-e packet obstruction is not replaced.

## 6. Verification and provenance

Executed local Python+SymPy exact regression twice, byte-identical logs: 150 recursive-vs-Mobius cyclotomic normalizations, 104 order-capacity checks (853 candidate labels), 363 synthetic exponent profiles/3087 divisor-upset profiles/601643 divisor memberships, 357 powerful-part refinements, 4146 repeated-anchor controls, 1025 high-block threshold tests and 1094 repeated-anchor threshold monotonicity tests. Synthetic labels and exponents need not be prime or actual UPN witnesses. Tests do not prove Matveev or the universal conclusions. Local code SHA256 0223d0a487b41b772769f5d6e052284da65aa641bf3df038c5a69eccc4981ed4 (git blob 5615f9e2e36b7966f2a8fc8e40edb273e0638b5a); log SHA256 8a337b8fed7e95702ba2b5165c144fa9bd78a942c676fc0277f15fa8b76e065e. Source and log supplied as current conversation files. Lean/lake not found in this runtime; no kernel compilation, official checker, submission, or node closure. Only compact new report on shared main; no giant ledger overwrite or modification of official submissions. Actual checkout storage guard not executed; size checked on new source. References: https://www.erdosproblems.com/1052 ; https://lefttosolve.com/p/Erdos1052.erdos_1052 ; prior report paths given above.
