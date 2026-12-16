# Comparable solutions: divisor-cell transfer budget (2026-12-16 JST)

M: paper proof (elementary + explicit Matveev); C: exact arithmetic regression only; O: original H2 and both R2 children open. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. No worldwide novelty or exhaustive reproof claim. Continues fixed-index-support-20261216, full-core-low-dyadic-20261216 and odd-packet-rational-anchor-20261216. Unlike a bounded-index-support result, no bound on either quotient's factorization, size, or number of new trees is assumed.

## 1. Exact comparable-pair setting

Let n,n' be distinct genuine even UPNs with the same source set S={2} union repeated odd primes, exponents f_b,f'_b, and f'_b=f_b M_b for every b in S with positive ODD integer M_b. Ordinary primes have exponent one. Their unique supplier follows from prod_{b in S}(b^f_b+1) prod_{p ordinary}(p+1)=2n. Every ordinary child is strictly smaller. Each source's complete ordinary forest at n is contained in the corresponding forest at n': b^f_b+1 divides b^f'_b+1, root labels persist and descendants are determined by recursively factoring p+1 outside S. All new ordinary forests are disjoint and closed under ordinary children, since old suppliers persist.

With I={b:M_b>1}, put mu=min_{b in I} f_b ln b, J=sum_{b in I} ln[(1+b^-f_b)/(1+b^-f'_b)]. Equality of both full abundances to 2 gives EXACT total log abundance of all new ordinary vertices =J, and 0<J<sum_{b in I} b^-f_b <= |I| exp(-mu). I is nonempty by deterministic closure.

## 2. Full divisor-cell decomposition

For h|M_b, h>1, set C_h=Phi_{2h}(b^f_b). The identity b^{f_b M_b}+1=prod_{h|M_b} Phi_{2h}(b^{f_b}) holds for odd M_b, with h=1 the original numerator. These factors are >1 (each complex primitive root z differs from 1, |b^f_b-z|>1). Ordinary roots in distinct factors cannot coincide, by multiplicity-one supply; their complete trees are disjoint and new for h>1. This partitions ALL new ordinary vertices, even if source primes divide multiple factors. Equivalently C_h is the product of original cyclotomic factors whose odd index k has excess k/gcd(k,oddpart(f_b))=h; this follows also from the identities for every g|M_b and divisor inversion.

Let F_h be abundance of the complete new ordinary cell, V_{h,r} the total supply of source prime r from C_h and all p+1 in this cell (direct factors included). Cancellation gives C_h F_h=prod_{r in S} r^{V_{h,r}}. Define D_h=f_b phi(h), R_h=C_h F_h/b^{D_h}. Every R_h is an S-unit. Put m=f_b*h/rad(h), x=b^-m. Mobius inversion (h odd) gives
    C_h/b^{D_h}=prod_{d|rad(h)} (1+x^d)^{mu_Mob(rad(h)/d)}.
Consequently |ln(C_h/b^{D_h})|<=x/(1-x^2)<= (4/3)b^-f_b, since x<=1/2. Since 0<=ln F_h<=J, we obtain
    |ln R_h| < (|I|+4/3) exp(-mu).                 (1)
There is NO factor 2^omega(h) in this error: the powers x^d are distinct and summable. Also prod_{b,h>1} R_h=1 by the two endpoint identities. For any odd source b, each h>1 has C_h odd (v2(b^{f_b g}+1) is constant for odd g, and Mobius sum is zero), not divisible by b, and >1. Either it has a foreign source factor, or it has an ordinary root with positive dyadic supply; hence R_h is nonneutral. For binary source, R_h=1 implies V_{h,r}=0 for every r!=2, i.e. a nonempty pure ordinary forest. These statements hold for arbitrary finite S, without an assumed bound on S, with (1) depending on its size.

## 3. Single-five quantitative form, both parities

Now S={2,5}, a=f_2,e=f_5, A=M_2,B=M_5. Assume a,e>=3, which holds for original H2: e>=41; a=1,2 impossible (see full-core-low-dyadic). For each solution X is binary-source five-supply (including direct 5), Y the five-forest total dyadic supply, so Y=floor(X log_2 5). This follows from the exact factors (1+2^-a)F2=5^X/2^Y in (1,2), (1+5^-e)F5=2^{Y+1}/5^X. Let Delta X=X'-X, Delta Y=Y'-Y; both nonnegative. Sum binary-cell foreign five charges c_h=V_{h,5} equals Delta X; sum five-cell foreign two charges c_h=V_{h,2} equals Delta Y (v2 of the direct five-source numerator stays 1). No assumption on e parity. Set
    eta=(10/3)exp(-mu)<ln 2, K=10^9, lambda=log_2 5,
    L_2=max(1,(-ln eta-eta)/ln5, exp((-ln eta)/K)/(4 exp(1))),
    L_5=max(1,(-ln eta-eta)/ln2, exp((-ln eta)/K)/(4 exp(1))).
For any paid binary cell, R_h=2^z 5^c with c>=1; for every five cell R_h=5^z 2^c with c>=1. By (1), |ln R_h|<eta, so z<0 and |z|<=4c. Distinct-prime factorization gives R_h!=1. The larger of the numerator/denominator of R_h is <=q^c exp(eta), where q=5 or 2 is the foreign base. The positive rational gap of min(R_h,R_h^-1) from 1 is >=q^-c exp(-eta), and <eta since 1-exp(-u)<=u. Thus c>=(-ln eta-eta)/ln q. Matveev in Q for two positive rational bases 2,5 gives |min(R_h,R_h^-1)-1|>exp(-K(1+ln(4c))); K=10^9 exceeds 1.4*30^5*2^4.5*ln2*ln5. Taking logs yields the other bound, c>exp((-ln eta)/K)/(4 exp(1)). A binary cell with no five-charge has R_h a power of 2, hence neutral by eta<ln2. Thus every nonneutral cell pays at least L_2 or L_5 as applicable.

## 4. Neutral binary cells: at most one per radical defect

Suppose binary h>1 neutral. Then F_h=1/(C_h/2^{D_h}), and the cell is nonempty and pure. With x=2^-m<=1/8, the Mobius leading sign must be -1: the remaining log terms in absolute value are <=x^3/(1-x^2)<ln(1+x). Moreover
    x-x^2/2-x^3/(1-x^2) <= ln F_h < x .
The upper follows from ln(1+x)<=x-x^2/2+x^3/3 and x<=1/8. Every cell prime p>2^m-1 because F_h<exp(x)<1/(1-x). Its leaves are distinct Mersenne primes 2^k-1 with k prime, k>=m+1>=4. Partition the forest into ascending paths from distinct leaves by selecting one child per nonleaf. Along a path parent-1>=2(child-1), so its reciprocal sum <=2/(leaf-1). If the first candidate 2^{m+1}-1 is absent, the distinct leaf exponents are odd and >=m+2. The total log abundance is then at most
    sum_{j=m+2,m+4,...} 2/(2^j-2) <= (2/3)x/(1-x/2) <= (32/45)x,
contradicting the lower band (>0.9x). Thus m is even and the leaf 2^{m+1}-1 must be prime and present. Since different cells have disjoint ordinary labels, for a fixed j=h/rad(h) at most one binary cell can be neutral. The number of possible j is prod_{r^u||A} u when A>1: its r-valuation is 0,...,u-1. Let P(A)=0 if A=1 or a odd, otherwise prod_{r^u||A} u. It can be decreased to the number of such j with a*j+1 and 2^{a*j+1}-1 both prime and some h of that defect having odd support size. This bound is a necessary condition, not a sufficient existence claim.

## 5. All-divisor transfer and local exclusion

For any comparable pair as in section 3, with N_2=max(0,tau(A)-1-P(A)), N_5=tau(B)-1,
    Delta X >= N_2 L_2,     Delta Y >= N_5 L_5,
    (1+lambda) Delta X + 1 >= N_2 L_2 + N_5 L_5.       (2)
Indeed each of at least N_2 paid binary cells and all N_5 five cells has its own disjoint charge. The floor relation gives Delta Y<lambda Delta X+1. In particular for odd a no binary cell is neutral, giving the FULL divisor count tau(A)-1. For squarefree A>1 at most one binary cell is neutral even if a even. This is stronger than summing over only a saturated divisor chain; it permits arbitrarily many new prime divisors and multiplicities.

Local bound: C_h F_h=b^{f_b phi(h)}R_h, with all supply nonnegative, hence c_h ln q <= f_b phi(h) ln b + eta, for foreign q. Thus any divisor h>1 with
    f_b phi(h) ln b + eta < L_b ln q                    (3)
must be neutral in binary, and is entirely impossible in five. For every prime r|B, take h=r to obtain
    e (r-1) ln5 + eta >= L_5 ln2.
For a odd every prime r|A satisfies a (r-1) ln2+eta>=L_2 ln5. For a even, at most ONE distinct prime r|A may violate this inequality (all prime-index cells share defect 1). With the preceding pure interval theorem, in an original H2 pair such a small r also cannot satisfy r^4|A and a phi(r^4) ln2+eta<L_2 ln5: each r^j,j=1..4 would then be neutral, yielding a pure interval a->a*r^4, excluded by full-core-low-dyadic-20261216 for the allowed even dyadic valuations. The proof of (2)-(3) does not require that extra prior theorem.
When four neutral prime-power cells occur, their product reconstructs the binary source at a*r^4. Retaining that intermediate ordinary forest and the original five forest gives an actual UPN because the normalized binary abundance is unchanged and source sets/exponents otherwise unchanged. Thus the pure-interval theorem is applicable even if the intermediate endpoint was not given initially.


In particular if both indices increase with mu->infinity, these conclusions force rapid foreign-transfer growth and, when the smaller old source exponent realizes mu, roughness of its quotient except for the stated binary exception. The right side of (3) grows exponentially in mu through Matveev, while the old minimal exponent is linear in mu. Still, the quotients may contain arbitrarily huge fresh primes, and an infinite family may be a divisibility antichain. Neither (2) nor (3) bounds X,a,e in the unrestricted setting. The case of one unchanged source is covered by the inequalities, but mu alone does not guarantee all quotients grow. No proof of uniform L or K, no absolute bound, no Lean or official submission.

## Sources and verification

- Exact assigned H2 and both open reductions: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; reduction PR https://github.com/lefttosolve2/open-math-agents/pull/169273 .
- Prior comparable-endpoint Matveev argument: ../fixed-index-support-20261216/PROOF.md ; prior pure interval and full-H2 core: ../full-core-low-dyadic-20261216/PROOF.md ; prior divisor charges for single solutions: ../weighted-packet-gap-20261214/PROOF.md and ../divisor-lattice-budget-20261215/PROOF.md .
- Bugeaud-Mignotte-Siksek, Annals of Mathematics 163 (2006), Theorem 9.4, real-field explicit Matveev specialization; https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf .
- Subbarao-Warren 1966 https://doi.org/10.4153/CMB-1966-018-4 ; Graham 1989 https://www.fq.math.ca/Scanned/27-4/graham.pdf ; Maciejewski bounded-box preprint https://arxiv.org/abs/2605.20475 .
- The exact arithmetic check covers Mobius grouping, defect counts, and pure band constants, not the truth of Matveev or existence of actual H2 pairs. Run python3 check.py. Prior 5311-path inventory and targeted recent reports; no claim of exhaustive independent reproof. Preserve large legacy ledger intact via immutable LEDGER_ENTRY.md.

