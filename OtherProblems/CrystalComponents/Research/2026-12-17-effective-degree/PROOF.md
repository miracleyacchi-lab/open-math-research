# Crystal components: effective noncoprime-degree bounds (2026-12-17 JST)

Status: partial mathematical proof and six fully covered index pairs; no solution of the general conjecture, no Lean or official-checker verification. Prior ledger: ../2026-12-17-bilu-tichy-gcd/PROOF.md, commit 3e28784adcf39b745889222952bc39f8b1a992c5. Original conjecture: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Targets: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3 and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2. Both individual pages were inaccessible in this turn; previous status is not independently refreshed. Related published method: Sz. Tengely, On the Diophantine equation F(x)=G(y), Acta Arith. 110 (2003), https://www.impan.pl/shop/en/publication/transaction/download/product/83860. The proof below is direct; it does not assume irreducibility of the two-variable difference or invoke an effective Runge theorem. No priority or full literature-deduplication claim.

## A. Root polynomial and exact denominators

For q>=4 define t_0=0,t_1=1,t_(i+1)=(q-2)t_i-t_(i-1)+1 and P_i(q)=2q t_i(q)(2t_i(q)-1)-1. The Vieta classification gives all crystals with q>=4 as these values for i>=2; q=3 has only 35. Let f_i(q)=(P_i(q)+1)/4, a monic rational polynomial of degree N=2i-1. Consider distinct indices 2<=i<j and a common divisor d>1 of 2i-1 and 2j-1. Put m=(2i-1)/d, n=(2j-1)/d. All of d,m,n are odd, with d>=3 and n>m. A collision requires p>q by monotonicity in index and parameter. Indeed the successive differences of t satisfy t_(k+1)-t_k=(q-4)t_k+(t_k-t_(k-1))+1, positive and nondecreasing with q for q>=4, by induction.

For q>4, let lambda>1 satisfy lambda+lambda^-1=q-2, and w=lambda^-1. Direct recurrence solution gives
 t_i=lambda^(i-1)*(1-w^i)*(1-w^(i+1))/((1+w)*(1-w)^2).
Put U_i=(1-w^i)*(1-w^(i+1)), V_i=(1+w)*(1-w)^2*w^(i-1)/2. Then
 f_i(q)^(1/d)=lambda^m H_i(w),
 H_i(w)=(1-w)^(-4/d)*[U_i*(U_i-V_i)]^(1/d).
The analytic branch near w=0 has H_i(0)=1; at positive sufficiently small w it is the positive real root. Write H_i(w)=sum_(k>=0) h_k w^k. Its coefficients are rational. Let c_k=(4/d)_k/k!, so (1-w)^(-4/d)=sum c_k w^k. Since U_i=1+O(w^i) and V_i=w^(i-1)/2+O(w^i), h_k=c_k for k<i-1 and h_(i-1)=c_(i-1)-1/(2d).

Define C_s(x) by C_0=2,C_1=x,C_(s+1)=x C_s-C_(s-1), so C_s(lambda+lambda^-1)=lambda^s+lambda^-s. Define the monic rational polynomial
 A_(i,d)(x)=h_m+sum_(k=0)^(m-1) h_k C_(m-k)(x).
It is the polynomial part at infinity of f_i(x+2)^(1/d): the difference is sum_(s>=1) (h_(m+s)-[s<=m]h_(m-s))*w^s. Except (i,d)=(2,3), m<i-1, so all h_0,...,h_m equal c_0,...,c_m. The exceptional polynomial is x+7/6, from f_2(x+2)=(x+2)(x+1)(x+1/2).

**Lemma A1 (exact denominator).** Set D_d(m)=d^m*prod_(ell prime,ell|d) ell^v_ell(m!). For every integer x, the denominator of A_(i,d)(x) in lowest terms is D_d(m), except (i,d)=(2,3), when it is 6. This is also the least common denominator of the coefficients. Proof: c_k=prod_(r=0)^(k-1)(4+dr)/(d^k*k!). For ell|d, ell is odd and every numerator factor is an ell-unit, so v_ell(c_k)=-k*v_ell(d)-v_ell(k!), strictly decreasing. For ell not dividing d, the arithmetic progression in the numerator has at least floor(k/ell^a) multiples of ell^a for each a>=1; hence v_ell(c_k)>=0. Thus all c_k for k<=m have denominators dividing D_d(m), and the valuation of the constant summand c_m is strictly smaller than that of every other summand c_k*C_(m-k)(x) at an integer x, since the C polynomials have integer coefficients. This proves the exact value denominator. Coefficient denominators divide D_d(m), and cannot have smaller lcm because evaluation already has that denominator. The exceptional x+7/6 is immediate. In particular A_(i,d)(x) and A_(j,d)(y) are never equal for integer x,y: at every ell|d their valuations differ, including the exceptional case at ell=3. Their difference, being nonzero, has absolute value at least 1/D, where D is the lcm of their denominators. D<=2 D_d(n)<=2 d^(3n/2), using v_ell(n!)<=n/(ell-1)<=n/2.

## B. Uniform explicit bound for every noncoprime degree pair

**Theorem B1.** If P_i(p)=P_j(q) for integers p>q>=4 and 2<=i<j with a common degree divisor d>1 as above, then
 q < 128*(4*d^(3/2))^n+3.
Proof: on the complex disk |w|<=1/4, i>=2 gives |U_i-1|<=1/16+1/64+1/1024<1/10 and |V_i|<1/4. Thus U_i and U_i-V_i are nonzero on the disk, and the branch of H_i is analytic there. Using |1-w|>=3/4 and d>=3 gives |H_i|<2 (bound (4/3)^(4/3)*(1.1*1.35)^(1/3)<2). Cauchy's coefficient estimate yields |h_k|<=2*4^k. For 0<w<=1/8 the Laurent remainder above gives
 |f_i(q)^(1/d)-A_(i,d)(q-2)| <=32*4^m/lambda.
For q>=11, lambda(q)>8 and lambda(p)>lambda(q). Equality of the f values gives |A_(i,d)(p-2)-A_(j,d)(q-2)| <64*4^n/lambda(q). Lemma A1 implies lambda(q)<64*4^n*D. As q=lambda(q)+lambda(q)^-1+2<lambda(q)+3 and D<=2*d^(3n/2), the assertion follows. For 4<=q<=10 it is automatic. This is uniform over all pairs satisfying the common-divisor condition, but the bound depends on the indices; no global bound on arbitrary pairs follows. A bound on p follows by monotonicity and P_i(p)+1>=P_2(p)+1>=p^3 for p>=4. Coprime-degree pairs are not treated by this argument.

## C. Tighter rational bound and exact checks

Let x=q-2 and F_i(x)=f_i(x+2). The polynomial A=A_(i,d) can also be computed by comparing degrees N-1 down to N-m in A^d and F_i; at each step divide by d. Put R_i=F_i-A^d, of degree <=N-m-1. For any polynomial F, use ||F||_1 for the sum of absolute coefficient values. Set T_i=ceil(max(2,2||F_i-x^N||_1,2||A-x^m||_1)), B_i=2^(d-1)||R_i||_1/d. For x>=T_i, both F_i(x)^(1/d) and A(x) are >=x^m/2. Factor F_i-A^d as the difference of dth powers, with sum of d positive factors in the quotient. Each factor in that sum is >=(x^m/2)^(d-1), and |R_i(x)|<=||R_i||_1*x^(N-m-1). Hence |F_i(x)^(1/d)-A(x)|<=B_i/x. Comparing approximations using Lemma A1 proves the rational bound
 q <= 2+max(T_i,T_j,ceil(D*(B_i+B_j))).
This does not use the sign of the first Laurent error. For completeness its coefficient h_(m+1)-h_(m-1) is c_(m-1)*(4/d-1)*(2m+4/d)/(m*(m+1)) except when (d,m)=(3,1),(3,3),(5,1), where its values are -7/36,73/486,-19/50 respectively. This follows from the expansion in A: h_k=c_k through m+1 unless (d-2)*m<=3, with the two boundary cases subtracting 1/(2d); the remaining (3,1) case follows directly from F_2. In particular R_i has degree exactly N-m-1 and leading coefficient d*(h_(m+1)-h_(m-1)). The diagnostic script independently checks this coefficient and the exact denominator formula for 82 pairs (i,d), 2<=i<=41 and d>1 dividing 2i-1.

Run `python3 verify.py --scan` (standard library only). The rational bound produces the following fully covered q ranges; no restriction on p besides p>q is imposed. For each modulus M in the script, every possible residue p is evaluated and q is retained only if P_j(q) modulo M is in that image. The sieve only removes provably impossible q. Survivors, if any, are checked by exact monotone integer search for p. All six scans completed; no survivor passed the modular sieve and hence no collision exists for these six index pairs.

| i | j | d | inclusive q_max | covered q>=4 | survivors |
|---|---|---|---|---|---|
|2|5|3|2251|2248|0|
|2|8|3|162622|162619|0|
|3|8|5|104178|104175|0|
|5|8|3|89151|89148|0|
|4|11|7|19147501|19147498|0|
|2|11|3|14241458|14241455|0|

Total 33,747,143 q values across the six pairs. This is finite computation combined with a proven bound, not a global bounded search substituted for the conjecture. `--pair I J` computes a chosen noncoprime-degree bound; `--max-q` controls the memory/work cap for a scan and explicitly reports a skipped scan. No claim is made for skipped pairs. All arithmetic for the proof certificates and congruences is exact. Lean not run. No submission to Left to Solve. The next obstacle is exclusion of all common-divisor pairs without enumerating the unbounded index set, and effective handling of gcd(2i-1,2j-1)=1.
