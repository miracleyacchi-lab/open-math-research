# Uniform global surplus theorem and dyadic survival pressure (2026-12-14 JST)

Status M / C / O. No official node closed. Live Left to Solve parent exact statement and four open children checked. Starting ledger blob 916c05b8ffc6ab901daa01f1e98cbdfe352f9528, 6021 lines, targeted heading and keyword review. Prior all-divisor-packet-density-20261214/PROOF.md and GROUP_OBSTRUCTION.md, Fibonacci-packet-density-20261214 and weighted-path-forest-entropy-20261213 credited. The latter uses a different weight (full multiplier, not just binary height). No exhaustive archive or world-priority claim.

## 1. Actual balance and notation
E = (2^a+1)(5^e+1)prod_P(p+1) = 2^(a+1)5^e prod_P p, P distinct ordinary odd primes outside 5. e=b*u, b=2^c, u odd, e>=2. All dyadic b, both e parities, including 8|e sibling. Each ordinary prime has unique supply. Q_d=Phi_(2d)(5^b), d|u, gives disjoint complete ordinary forests. Every packet has >=1 leaf. B3=v3(n)-v3(2^a+1)-v3(5^e+1) in {0,1}. Let L5 be total five-source leaves and D=L5-tau(u)+B3. Distinct packets requiring an extra leaf or 3-supply give D >= their count.

## 2. Uniform mixed-divisor group obstruction
Inherited high-radical congruence: if R=rad(d), omega(R)>=6, z=d/R, s=1+c+v2(phi(R)), then T=(Q_d-1)/2^s is odd and
T = 31*z*oddpart(phi(R)) mod 64.
This follows from the prior all-divisor 2-adic log expansion: nonlinear terms have valuation >=s+omega(R)+c, and log(Q)-(Q-1) valuation >=2s-1>=s+6; log(5)/4=31 mod64. Also v5(Q_d-1)=b*z>=1. Q_d=1 mod3 (even b by evaluation at 1, b=1 by ordinary 3 already in Q1). If the packet has one leaf, its initial forced rows reach p0=1+2T, 1 mod3 and 1 mod5. If z*oddpart(phi(R)) is either +1 or -1 mod64, then T=31 or 33 mod64 respectively. h=v2(p0+1) is 6 or 2 respectively, w=v5(p0+1)=0. Its odd quotient is >1: T=31 is impossible because 5|T, hence T>=95 for the first case, and T>=33 for the second. Thus the only child is 2 mod3 and supplies3. This extends the previous +1-only squarefree count.

Write u=prod q_i^k_i, r=omega(u). In G=(Z/64Z)^*/{+1,-1}=C16, let g_i(0)=1 and g_i(j)=oddpart(q_i-1)*q_i^(j-1) for j>=1. Under independent uniform j_i in {0,...,k_i}, prod g_i(j_i)=1 in G iff z*oddpart(phi(rad(d)))=+/-1 mod64. In F2[G], augmentation ideal I satisfies I^16=0. The indicator f(j)=[identity]prod_i(1+(g_i(j_i)-1)) is a sum of functions on <=15 coordinates, nonzero because f(0)=1.

General mixed-alphabet support lemma: if nonzero F2-valued f is a sum of functions on <=h coordinates and coordinate sizes are m_i, its support probability is >=1/prod_(largest min(h,r))m_i. Proof by induction on h: nonzero constant trivial; otherwise a difference between two values in a coordinate is a nonzero function of interaction degree <=h-1, and for each point in its support at least one extension is nonzero. Multiply by 1/m_i and use induction on the remaining coordinates. No polynomial interpolation, prime distribution, or independence beyond the uniform Cartesian domain is needed.

Let C15 be product of largest min(15,r) values k_i+1; Z5=sum_(S subset {1,...,r}, |S|<=5) prod_(i in S)k_i. Removing all low-support divisors yields the new all-multiplicity weighted bound
D >= tau(u)/C15 - Z5.
It may be negative, in which case D>=0 is retained. Also when k_i<=K, inclusion probabilities >=1/2, so by coupling to independent fair coins,
D >= tau(u)*((K+1)^(-15) - 2^(-r)*sum_(j=0)^5 binom(r,j)).
No addition to previous signed counts without overlap audit. For K=1,2,3,4, exact thresholds ensuring the second term <=(K+1)^(-15)/2 are r=35,46,53,59 respectively; binomial lower tail decreases in r. Thus if max k_i<=4 and r>=59, tau(u)<=2*5^15 D; if r<=58, tau(u)<=5^58.

For any q^k||u, k>=5, inherit the all-divisor four-layer obstruction (same proof also for arbitrary dyadic b): for each v|u/q^k, q^j v (1<=j<=k) yields at least floor((k-1)/4) marked packets. For q=3 mod4 normalized mod4 signs alternate; for q=1 mod4 either all are marked by T=1 mod4 or each block of four consecutive j>=2 traverses two free binary bits and the prior two-bit virtual path forces a mark. Sum disjoint lines and use 9 floor((k-1)/4)>=k+1 for k>=5, giving tau(u)<=9D. Combining ALL cases,
tau(u) <= max(5^58, 2*5^15 D).
For tau(u)>5^58, L5 >= (1+1/(2*5^15))*tau(u)-B3. In particular bounded surplus implies bounded divisor complexity, with no prime sizes/classes/multiplicity assumptions. Not an absolute bound on surplus, tau, L5 or e; large prime e still open.

## 3. Exact mod-625 adaptive path pressure
Previous Fibonacci bound used arbitrary deterministic parity w, ignoring how w is forced by virtual r. Let virtual r be a positive 5-adic unit rational, w=v5(r+1), y=(r+1)/5^w. For a downward one-child step, r'=y/2^h, h>=1, h+w odd. Work modulo 625=5^4. The 500 units are exactly 2^i (0<=i<500) by LTE, and a state is r mod625. If r!=-1, then w=v5(r+1)<4 is known and y is fixed modulo 5^(4-w), allowing all unit lifts modulo625. If r=-1 allow either parity and all unit y. This over-approximates actual trajectories. Choices of parity and y are made before the next height h, as actual r fixes both.

For x=16/25 and P=500, a positive integer potential V on states satisfies, for every allowed pair (w mod2,y),
200 * sum_(1<=h<=P,h+w odd) 16^h*25^(P-h)*V(y*2^(-h))
 <= 199*(25^P-16^P)*V(r).
Min V=379829, max V=1000000, 2875 cases. This is an exact finite certificate. To construct V, start all V=10^6, 120 fixed-point iterations: truncated weights c_h=floor(10^12*(16/25)^h), 1<=h<=60; row score=max over allowed (parity,y) sum c_h V(y*2^-h), h+parity odd. Normalize all scores to max 10^6 and round half up. The final verification is independent of convergence or rounding. For full periodic sums, divide the integer inequality by 200*(25^P-16^P). Then sum over all h>=1 of x^h V(next)<=199/200 V(r).

Define A_N(r) as upper count of free binary residues, with N bits after the odd bit, which avoid bad parity through all determined steps. A_0=1, and
A_N(r)=1+max_(parity,y) sum_(h<=N,h+parity odd) A_(N-h)(y*2^-h).
The 1 is the residual class with undetermined height. Exact virtual trajectories are bounded by this adaptive recurrence since each height h corresponds bijectively to all remaining odd residues. Normalize V by 10^6 so min>=1/3, max=1. Induction with the certificate gives A_N(r)<=600 V(r)x^-N: 1+(199/200)*600 V(r)x^-N<=600 V(r)x^-N. For any fixed binary prefix with N free bits, consume its deterministic prefix first. If remaining fixed precision is t+1, possible h=t+l, 1<=l<=N, and replace y by y*2^-t, parity by w+t mod2. That residual branching is bounded by unrestricted state r=-1. Thus universal prefix bound
U_N=min(F_(N+2), A_N(624), floor(600*(25/16)^N)).
A_N is a finite recurrence for small N; no N cutoff in the analytic inequality. Growth exponent log_2(25/16)=0.64385618977, smaller than log_2(golden_ratio)=0.6942419.

For the actual packet exponent line of the previous Fibonacci theorem, retain its isometry, J_N=2+ceil(log_3((N+2)^2)), actual precision m>= (t+N+2)^2 and no early terminal leaf proof. With N=floor(log2 k), replace E(k) by E_new(k)=min(k,J_N+2 U_N). All q,b,v uniform, both parities and sibling. Then L5>=tau(u)+tau(u/q^k)*(k-E_new(k))-B3; E_new(k)=O(k^0.643856...). The Fourier same-class theorem also replaces F_(N+2) with U_N, preserving eta->0 and improving its exponent. No general near-doubling claim across arbitrary classes; section 2 supplies a smaller uniform positive surplus.

## 4. Verification and boundary
Local standalone stdlib exact Python check.py ran twice byte-identical. SHA256 script effc9a0f021bfafdd072aeed74d41ac9bca8bc4a82def5828d922840818e457b, output 451cbe433a5a25fa45f9df14b7e2696f047ae3c34f77e1c02adca7ca7d2de1ee. Output: {"finite_recurrences":32000,"group_profiles":1920,"max_weight":1000000,"min_weight":379829,"pressure_cases":2875,"pressure_states":500,"thresholds":{"1":35,"2":46,"3":53,"4":59},"unrestricted_state_counts":{"4":8,"8":52,"12":310,"16":1847,"24":64626,"32":2258040,"48":2755404625,"64":3361492812600}}. Synthetic group distributions not UPN candidates; pressure certificate is exact, group theorem is proven mathematically, no inference from finite sampling. Compact deterministic certificate below/companion replay equivalent, not necessarily byte-identical to local script.
No new Lean, kernel, axiom or official checker/submission, no absolute a/e/L/K/surplus cap, no original or child closure. In particular bounded tau with unbounded prime exponent and unrestricted fixed-e remain. Prior local pressure proof weighted by full multiplier is a different result. Current literature: Subbarao-Warren 1966 DOI 10.4153/CMB-1966-018-4, Maciejewski arXiv:2605.20475 (thinness, not finiteness). Targeted review, not all proof files independently rebuilt. Official parent https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; prior PR169273 is a reduction only.
