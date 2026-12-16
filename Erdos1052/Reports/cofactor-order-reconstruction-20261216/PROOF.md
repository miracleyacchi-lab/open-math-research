# Exact cofactor-order reconstruction and dominant-root localization (2026-12-16 JST)

Status M (elementary paper proof), C (executed finite arithmetic controls), O (assigned H2 and Erdős 1052 remain open). No Lean/kernel/official submission. Extends terminal-defect-cofactor-20261216, arbitrary-terminal-root-core-20261216 and mod4-terminal-defect-floor-20261216. Compared primitive-order-quotient-20261214 (different path cofactor and analytic bound), smooth-cofactor-prime-power-aggregate-20261211 and small-cofactor-three-track-20261210. Targeted comparison, not a comprehensive priority audit.

## 1. Exact integer order dichotomy

Let b>=2, E>=1, p be a prime divisor of Q=b^E+1, and M=Q/p>2. No forest assumptions are needed. Since b^E=-1 mod M, and -1 has order two modulo M, ord_M(b)=2g with g|E, E/g odd, and b^g=-1 mod M. Hence M | b^g+1 | Q=Mp. Since p is prime, either g=E, or b^g+1=M. In the former case E=ord_M(b)/2. In the latter with g<E, the quotient p=(b^E+1)/(b^g+1) is prime. Its odd index ratio E/g must be a prime r: any nontrivial proper divisor of that ratio would factor the quotient into two integers >1. Write E=G u and g=G v with G a power of two and u,v odd, v|u. If u contains a prime other than r, the cyclotomic factorization of b^(G u)+1 shows that at least two divisor-index packets occur in the quotient (indices r^j and r^j s, where r^j exactly divides u and s is another prime of u). Each packet Phi_(2d)(b^G)>1, because each primitive root has distance strictly greater than b^G-1 from b^G. Thus E=G r^j, g=G r^(j-1). This proves the exact dichotomy; no Zsigmondy theorem or lower bound on a prime order is required.

## 2. Five-side reconstruction and counting

In the single-five UPN setting use a=v2(n), e=v5(n), and the two source forests, unique ordinary prime suppliers and transfer X, Y=floor(X log_2 5) as in the preceding reports. Thus X>=1, e>=X, five-side ordinary totals are H=Y and W=e-X. For an ordinary true five root p define Q=5^e+1, M=Q/p, h=v5(p+1), d=(M+1)/5^h. It is a positive integer by p(M+1)=5^e+(p+1); h<e and d=3 mod 4. In literal H2 e>=41 and e=G u, G in {1,2,4}, odd u>1. Here M>2: if Q=2p, the proper even divisor 5^G+1>=6 could not divide Q. Set D=log_5 d and c=log_5 2. If h>0, write e=kh+s with 0<=s<h. Then M|d^k+5^s, whence d^k>=d5^h-1-5^(h-1)>=d5^h/2. Therefore h(h+D-c)<=eD. Since d>=3, in all cases h<sqrt(eD) (h=0 immediate). This is the terminal charge inequality already proved in terminal-defect-cofactor-20261216, recalled here for the new application.

Full-order case: e=ord_(d5^h-1)(5)/2. Thus a pair (d,h) determines at most one exponent e. For fixed integer B>=3 and e<=N, the number of DISTINCT possible full-order exponents with at least one root of defect d<=B is at most B(1+floor(sqrt(N log_5 B))). In particular this is O_B(sqrt N), not a uniform bound on e. If also the charge gap e-X<=W0, then h<=W0 and e<=ord_M(5)/2<=phi(M)/2<M/2<B5^W0/2.

Deficient-order case: e=G r^j, g=G r^(j-1), p=(5^e+1)/(5^g+1) is prime. Since p=1 mod 5, h=0 and d=5^g+2. If j>=2 then r<=g and e=gr<=g^2<=(log_5(B-2))^2. The earlier mod4 floor gives the stronger factor G in the denominator for composite u, which is retained. If j=1 the only remaining deficient-order possibility is e=G r with the entire nonbase cyclotomic packet a single prime.

Consequently outside this singleton prime-index exception, the set of possible five exponents with at least one defect <=B has O_B(sqrt N) elements <=N. More generally, for fixed 0<=delta<1/2, outside singleton prime-index exceptions, the set of possible e<=N with some d<=e^delta has O_delta(1+N^(1/2+delta) sqrt(log N)) elements: the full-order proof uses B=floor(N^delta); deficient j>=2 implies e<=(delta log_5 e)^2 and hence only finitely many such e. This is a sparsity bound on distinct exponents, NOT their absolute upper bound and not a count of actual solutions.

## 3. Localization to one root tree

Let T_p be the full tree below the true root p. Write H_out,W_out for the total ordinary 2- and 5-valuations outside T_p in that source. Multiplication of all ordinary rows of these other trees telescopes because each nonroot label has a unique supplier. Let F_out be their product of (1+1/q); F_out<2 follows from the unitary perfect product identity with positive source contributions. For the five source, its other true-root product is M/2. Thus
  2^H_out 5^W_out = (M/2) F_out < M < d5^h,
  c H_out+W_out < D+h < D+sqrt(eD).
Also p=Q/M>5^(e-D-h). Every other true five root q divides M and 5^v5(q+1)<=q+1. Its terminal defect d(q) satisfies
  d(q) > 5^e/(q 5^v5(q+1)) >= 5^e/(M(M+1)) > 5^(e-2(D+h)).
In particular along a sequence with bounded d and e->infinity, ALL other roots have exponentially large defects 5^(e-O(sqrt e)), while the entire exterior smooth charge is O(sqrt e). If e=O(X), the chosen tree contains Y-o(Y) of the transferred 2-height. There is no assertion that its internal structure has bounded complexity.

For the binary source, direct 5-supply is c0=v5(2^a+1), other true-root product is M/5^c0, and telescoping gives
  5^c0 2^H_out 5^W_out = M F_out < 2M < 2^(h+1)d.
All true binary roots have h<=2 (even a forces p=1 mod4; odd a excludes p=5,7 mod8 by the supplement for the quadratic character of 2). Thus
  H_out+(W_out+c0)log_2 5 < 3+log_2 d.
For d<=B all smooth charge outside one root tree, including direct 5-charge, is absolutely bounded in terms of B. This does not bound the inside tree. In the full-order case a<=phi(M)/2<M/2<2B. If a is even one can replace 2B by B. The exceptional class is the top prime-power quotient from section 1, or the separate M=1 Fermat case. This is consistent with previous terminal classification, not a claimed solution of the prime-index branch.

## 4. Additional singleton congruence tests

For e=G r, r odd prime, set x=5^G, p=(x^r+1)/(x+1) prime. The base ordinary trees for G=1,2,4 have labels respectively {3}, {13,7}, {313,157,79}, from the factorizations of 5^G+1 and the ordinary successor rows. Since these trees are already supplied, no q in their label sets can divide p+1. If q|x+1, the alternating quotient evaluated at x=-1 gives p=r mod q, so r!=-1 mod q. If q does not divide x+1, then p+1=(x^r+x+2)/(x+1), and x^r cannot be -(x+2) mod q. The exact small modular computations in check.py give:
 G=1: r!=2 mod3;
 G=2: r!=12 mod13, r!=0 mod3;
 G=4: r!=312 mod313, r!=0 mod39, r!=10 mod39.
Several are redundant for literal H2; these are only necessary congruences, not a covering of all possible r or a novelty assertion. In particular the r=1 classes survive these tests.

## 5. Verification and scope

Executed check.py (Python with SymPy): 176 arithmetic cofactor-order controls (149 full order, 27 deficient), exact terminal charge and other-root inequalities, complement identities on the fifth known UPN, reserved-root modular controls. Numerical controls are not proofs of the universal claims; the proofs above are exact integer arguments. The exploratory e=2 mod4 prefix enumeration was time-limited and did not establish any branch exclusion; it is not used in this proof. No Lean verification, kernel result, official submission, or global absolute bound. Main unresolved possibilities include unbounded terminal defects, the singleton prime-index case, and unbounded sparse full-order indices with one growing dominant tree. Bounded defects are not established for all solutions. See https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .
