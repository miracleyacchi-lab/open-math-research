# Congruence-connected frontier bound for every binary prime-power layer
2026-12-15 JST. Paper-level continuation of the single-five H2 research. An explicit upper bound for the binary exponent in terms of a selected boundary mass. This is not an absolute bound, not a Lean proof, and not closure of official H2.

## 1. Exact setting and true roots

Let n=2^a 5^e prod_{p in P} p be unitary perfect, a,e positive, P distinct odd primes other than 5. Its equation is
(2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p.
An ordinary prime occurs exactly once on the right, so each ordinary prime has precisely one supplier on the left. Rows p+1 have the form 2^h_p 5^w_p prod(children), h_p>=1,w_p>=0; every ordinary child is smaller than its parent. Distinct disjoint factors of the source numerator have disjoint complete ordinary descendant forests. Their combined abundance is <2 by the full unitary-perfect equation.

Write a=b*u, b=2^t, u odd. For any odd prime power d=q^j dividing u, set M=bd, m=M/q, D=M-m and Q=(2^M+1)/(2^m+1). These are cyclotomic factors Phi_{2bq^j}(2), pairwise disjoint in the ordinary support. Also take base Q_0=2^b+1 with M=b. Put c=v5(Q) (or v5(Q_0)). Its ordinary root product is Q/5^c. Every ordinary root p of the quotient has ord_p(2)=2M: the order divides 2M but not M, and any smaller odd part divides 2m and forces p to divide 2^m+1, contradicting exact multiplicity one in 2^a+1. The same order statement holds for base Q_0 because b is dyadic. Consequently p=1 mod 2M.

For the complete forest, Q F=2^H 5^W, H=sum h, W=c+sum w. Since Q<2^D and F<2, H<=D in the quotient case; base H<=b+1 since Q_0<2^(b+1). In both cases the number of rows is <=M+1. Empty forests are allowed.

## 2. Root-connected congruence cut

For any divisor ell>=2 of 2M, retain all ordinary roots and all vertices reachable from them along paths entirely consisting of labels p=1 mod ell. Denote the resulting root-connected set by G. Let U be the product of every immediate child outside G of a vertex in G (empty product 1). These are distinct ordinary primes, not the entire complement. Let
H_G=sum_{p in G}h_p, W_G=sum_{p in G}w_p,
A=5^(W_G+c) U, F_G=prod_{p in G}(1+1/p).
The integer A is positive and odd. Telescoping the retained rows, with no incoming ordinary factors except the source roots, gives
Q F_G = 2^H_G A.
This equality would not in general hold for an arbitrary collection of vertices of residue 1 not connected to roots.

Let L=1+ln(M+1). Each label retained is 1+ell*i with distinct positive integer i. If there are k rows, then
F_G-1 <= F_G ln F_G <= 2 sum_{p in G}(1/p) <= 2 L/ell,
using F_G<2 and k<=M+1 (also valid for k=0).

For odd ell, a unary modal row p=2s-1 has p=1 mod ell iff s=1 mod ell. Hence a boundary exit for ell=d cannot occur on a modal unary row. The full-modulus cut ell=2M does not require this property.

## 3. Quotient case: two exact normalizations

Let f=Q/2^D=(1+2^-M)/(1+2^-m), 1/2<f<1. Then
S0=f F_G=A*2^(H_G-D)>1/2,
S1=(1+2^-M)F_G=(2^m+1)A*2^(H_G-M)>1.

If S0=1, oddness gives A=1 and H_G=D. Thus c=W_G=0 and U=1. Root connectedness and empty boundary imply that G is the complete forest, and it is pure. The inherited all-size pure quotient classification (pure-quotient-closure-20261209) then gives (m,q)=(1,3),(1,5),(1,7),(2,3). Hence M<=7 and ell<=14. This is the only use of that paper-level dependency.

If S0!=1, the reduced denominator of S0 is at most 2A because S0>1/2; if the exponent of 2 is nonnegative its denominator is 1. The nonzero rational gap and f<1 give
1/(2A) <= |S0-1| <= F_G-1+2^-m.
If 2^-m<=1/(4A), this implies F_G-1>=1/(4A) and ell<=8 A L.

Otherwise 2^m<4A, so B=(2^m+1)A<=5 A^2. The reduced denominator of S1>1 is at most B. Thus
1/(5 A^2) <= S1-1 <= F_G-1+2^(1-M).
If 2^(1-M)<=1/(10 A^2), this implies ell<=20 A^2 L.
Otherwise M<1+log_2(10 A^2) and ell<=2M<=20 A^2; for the last inequality use 1+log_2 y<=y for y>=2, applied to y=10A^2.
All cases including the exceptional pure quotients give
    ell <= 20 A^2 (1+ln(M+1)).

For fixed small m the second normalization alone works: if 2^(1-M)<=1/(2B), then ell<=4B L; otherwise M<1+log_2(2B)<=2B and ell<=4B. Hence ell<=4B L for every m, irrespective of S0. In particular for b=2,j=1, B=5A and ell<=20 A L. The general quadratic bound avoids any exponential dependence on m.

## 4. Base and full-modulus bound

For base Q_0 with M=b, use S1=(1+2^-M)F_G=A*2^(H_G-M)>1. Its reduced denominator is at most A, so
1/A <= S1-1 <= F_G-1+2^(1-M).
If 2^(1-M)<=1/(2A), ell<=4A L. Otherwise M<1+log_2(2A)<=2A, hence ell<=4A. Thus ell<=4A L also in the base case.

Now set ell=2M. Both cases give M<=10 A^2 (1+ln(M+1)). Since M>=1, 1+ln(M+1)<=2+ln M. For B>=1, x>=1 and x<=B(2+ln x), one has x<=8B ln(4B): t/(2+ln t) is strictly increasing on [1,infty), and at t=8B ln(4B), with J=ln(4B)>=ln4, 8J>2+ln t=2+J+ln2+ln J (use ln J<=J). Consequently
M<=80 A^2 ln(40 A^2)<=320 A^3<=400 A^3,
since ln40<4 and ln A<=A-1. This is uniform over all b,q,j, with the only variable A being the local charge and frontier product. No total forest height or width is needed.

For first layers b=2,j=1 the fixed-m estimate gives M<=10 A L and consequently M<=80 A ln(40 A), rather than the cubic bound.

## 5. Aggregate exponent upper bound

For the binary base and the highest prime-power divisor d_i=q_i^j_i for each q_i|u, take separate full-modulus cuts as in Section 2. These source factors divide the binary source, with disjoint ordinary supports. Define
A_* = product_{i=0}^r A_i
    = 5^(sum_{i=0}^r(W_Gi+c_i)) product_{i=0}^r U_i.
All boundary labels are distinct and there is no double counting of charge. The base M_0=b, M_i=b q_i^j_i, and
a=b prod q_i^j_i <= prod_{i=0}^r M_i <=400^(r+1) A_*^3.
If a prime-power A_i=1, the cut is a complete pure quotient, so q_i belongs to {3,5,7} by the classification. Every other prime-power A_i is an odd integer >=3. Thus r<=3+log_3 A_* and
    a <= 400^4 A_*^9
because 400<3^6. The bound includes u=1, base-only, and all dyadic strata. This is a non-asymptotic all-parameter inequality.

## 6. Remaining obstruction and source

A_* is not itself bounded by an absolute constant here. The exponent bound doesn't permit replacing it by a constant, nor does it bound e or the total transfer X. The exact support of the boundary, in particular the first exits from the odd-modulus root-connected cut, remains a target for further arithmetic estimates. The odd-modulus and full-modulus cuts need not coincide. The existing pure-case classification is used at paper level, not re-formalized in Lean. The finite replay tests local instances and exact algebra; it is not the universal proof.

Sources:
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Pure quotient classification (read blob 02d98e618f9b2365b18d7b94f3f431a6b4cc3069): https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/pure-quotient-closure-20261209/PROOF.md
- Preceding global binary charge report: https://github.com/miracleyacchi-lab/open-math-research/blob/88423ffd5c1e794769e5601bbc46918f8c6414a5/Erdos1052/Reports/binary-global-charge-20261215/PROOF.md

## 7. Replay

Two byte-identical local executions: 30 candidates, 9 admissible local forests after the ordinary source overlap exclusion, 39 congruence cuts, 27 nonempty boundaries, three aggregate examples. The examples are replayed source selections, not a search for new unitary perfect numbers. SHA256SUMS verifies the report, script and log.
