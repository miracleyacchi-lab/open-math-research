# Effective radical-rank bounds for cyclotomic packets (2026-12-16)

Status M (elementary paper proof), C (finite arithmetic checks), O (no official node closed). Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2 children. No exponent congruence restriction in the mathematical statements below. This strengthens Reports/local-packet-charge-20261216: explicit arbitrary-rank bounds and a sum over ALL divisors, not only prime-power divisors.

## 1. Exact packet and prefix isolation
For an even unitary perfect n, let S={2} union the repeated odd prime bases. Fix odd q in S, exponent Gd with G a power of two and d odd. For k|d set Q=Phi_(2k)(q^G), D=G phi(k). The ordinary (odd exponent-one) roots of Q and their descendants form P_k. Ordinary suppliers are unique by prod(p^v_p(n)+1)=2n, and these packets are disjoint. Let C be the product of all prime powers at bases in S\{q} in Q and the p+1 for p in P_k; W the corresponding q-valuation sum; F=prod_{p in P_k}(1+1/p); f=Q/q^D; U=fF=C q^(W-D). Thus 1<=F<2, Q<=C prod P_k, |P_k|<=v2(C). For k>1 Q is odd. For k=1 Q=q^G+1 is even. In both cases C>=2: if C=1 there are no ordinary vertices and Q<=1, impossible. Q>1 follows from the formula below (for k>1 D>=2m and f>1/2).

Fix C<=C0, integer C0>=2; h=floor(log2 C0), E0=2C0. For integer E>=1 let B(E)=[8(h+1)E]^(2^h-1). The prefix isolation lemma of the preceding report works with the weaker hypothesis T!=F_j for every proper prefix F_j of the sorted product F. If T has reduced denominator <=E and |F-T|<1/(4 E B(E)), then prod P_k<=B(E). Proof: set B_0=1, B_(j+1)=8(h+1)E B_j^2, R_j=prod_{i<=j} p_i. The proper-prefix gap is >=1/(E R_j). If R_j<=B_j and next p>8(h+1)E B_j, the remaining difference F-F_j<=2h/p<1/(4E B_j); add the approximation error to contradict the gap. Induct. Empty product immediate. One sufficient non-equality condition is v2(T)>=v2(F), since every omitted odd prime contributes a positive two-valuation.

## 2. Uniform base and powerful-part bound, no radical hypothesis
For k>1 put m=Gk/rad(k), R=rad(k), z=m log2 q. Mobius inversion yields
f=prod_{s|R}(1+q^(-ms))^mu(R/s), D=m prod_{r|R}(r-1).
The sum of absolute logarithms is <=sum_{s>=1}q^(-ms)<=1/2. In particular 1/2<f<2, U>1/2 and its reduced denominator is <=E0. The error |F-U|<8q^(-m) follows from |exp(x)-1|<=2|x| for |x|<=1/2 and F<2. Since every s is odd, v2(q^(ms)+1)=v2(q^m+1); the Mobius exponents sum to zero, so Q is odd and v2(U)=v2(F). If q^m>32 E0 B(E0), isolate with T=U and get q^D=Q/f<2C0 B(E0), a contradiction. For k=1 put m=G: f=1+q^(-G), U>1, denominator <=E0, v2(U)>v2(F), and the same contradiction holds. Consequently, for ALL packets, independently of q and omega(k),
q^m<=32 E0 B(E0), hence z<=log2(32 E0 B(E0))<A,
where A=2^h(2h+12). Indeed log2 E0<h+2 and log2(8(h+1))<=h+3 imply z<=(2h+5)2^h+2-h<A. In particular q cannot escape while the foreign product C stays bounded.

## 3. Effective bound on each radical prime, including arbitrarily large ranks
For k>1 order the distinct primes of R as r_1<...<r_s. Put P_j=prod_{i<=j}(1+r_i), R_j=prod_{i<=j}r_i (empty products 1). For j<s use the rational truncation
f_j=prod_{v|R_j}(1+q^(-mv))^mu(R/v), T_j=U/f_j,
E_j=E0 2^(2^j) q^(m P_j).
The denominator of T_j is <=E_j, since each inverse factor has denominator <=2q^(mv) and sum_{v|R_j}v=P_j. The omitted divisors are >=r_(j+1). Hence |log(f/f_j)|<=sum_{v>=r_(j+1)}q^(-mv)<=(3/2)q^(-m r_(j+1)), and |F-T_j|=F|f/f_j-1|<8q^(-m r_(j+1)).

Prefix non-equality: if j>=1 the Mobius exponents of the truncation sum to zero, hence v2(f_j)=0 and v2(T_j)=v2(F). If j=0 and mu(R)=-1 then v2(T_0)>v2(F). If j=0 and mu(R)=+1, it suffices that an odd prime p|q^m+1 has v_p(C)<v_p(q^m+1). Such p is not q; if ordinary it belongs to an earlier packet (q^m+1 divides q^(Gd)+1 and is the product for indices dividing k/rad(k), all proper divisors of k), so p is not a denominator of any prefix in this packet. If repeated it is never an ordinary denominator. Thus v_p(T_0)<0<=v_p(F_i) for every prefix. In the sole repeated odd base 5 case the deficit condition always holds: 5^m+1>2 and is 2 mod 4, and all its odd prime divisors are ordinary, while C=2^H. No restrictions on m parity. In general, for even s and absence of an odd deficit, this step is NOT established.

If q^(m(r_(j+1)-1))>32 E_j B(E_j), the error is less than 1/(4 E_j B(E_j)); isolation gives q^D<2C0 B(E_j), contradicting D>=m(r_(j+1)-1). Therefore
z(r_(j+1)-1)<=log2(32 E_j B(E_j)).
This is an explicit rank-by-rank bound, not a compactness argument. Using log2 E_j<h+2+2^j+zP_j, log2(8(h+1))<=h+3, z>=1, P_j>=4^j>=2^j gives
r_(j+1)+1 <= 7+2^h(2h+5+2^j+P_j) <= A P_j.
Thus P_(j+1)<=A P_j^2 and P_s<=A^(2^s-1). Together with z<A this proves
Gk log2 q = z prod_{i=1}^s r_i < A^(2^s) <= 2^(5h 2^s).
For k=1 use section 2 and s=0. The last inequality uses 2h+12<=2^(4h), h>=1. This explicit bound is uniform in the odd base q and the other repeated bases; for k>1 it needs either odd omega(k) or the odd deficit above. The powerful-part bound of section 2 never needs this condition.

## 4. Global aggregate for sole repeated odd base 5
Write e=Gd, d=prod_i r_i^u_i, H_k=v2(C_k), X=total five-charge from the binary source and its whole ordinary forest. The source abundance identities A_5=2^H5/5^X, A_2 A_5=2 and A_i>1 give H5=sum_{k|d}H_k=1+floor(X log2 5). Every packet has H_k>=1. From section 3 with C0=C_k=2^H_k:
2^(-omega(k)) log2(Gk log2 5) < 5 H_k.
Sum over every divisor, including k=1. Set W(d)=prod_i(1+u_i/2). Factoring the weighted divisor sums gives
W(d)[log2(G log2 5)+sum_i u_i(u_i+1)/(2(u_i+2)) log2 r_i] <= 5(1+floor(X log2 5)).
Since (u+1)/(2(u+2))>=1/3 for u>=1, W(d) log2 e <= 15(1+floor(X log2 5)). For squarefree d this says (3/2)^omega(d) log2 e <=15 H5. This is an unconditional necessary inequality in the full target domain, also the 8|e sibling and without the target congruence exclusions. It strengthens the earlier prime-power-only weighted sum in regimes with many distinct large exponent factors; it is not claimed uniformly sharper for all d.
Each Q_k has an ordinary odd root, so its packet has a leaf: tau(d)<=L_5. For fixed leaf count L0 this gives 2^omega(k)<=L0 and hence Gk log2 5<2^(5 H_k L0). This is lower control on local charge, not an upper bound for leaves or exceptions. No bound on X,a,L,K follows. In the general moving-base setting section 2 alone excludes an escaping odd source q with a bounded foreign product in even one packet. For k=1 it gives G log2 q<=log2(32 E0 B(E0)) without any condition on other bases. Section 3 extends to the stated odd-deficit regime.

## 5. Audit and scope
No external analytic theorem, no assumed bound on k, prime orders, leaves, exceptions, or other packets. Finite arithmetic scripts check identities, error bounds, valuation cancellation, constants, and aggregate coefficient algebra, not existence/nonexistence of UPNs. No Lean kernel/checker or formal submission. No official node closed; both R2 children still open on public parent page. Proof is independent of the 2026-12-09 conditional checkpoint/two-block methods. Full historical novelty and authenticated lease audit incomplete. Sources: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; https://github.com/miracleyacchi-lab/open-math-research/tree/f5e255f4cbf3d4796b49794ba5e83011a6de1c8e/Erdos1052/Reports/local-packet-charge-20261216 .
