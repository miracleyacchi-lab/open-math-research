# Erdős 1052 — H2: global prime-support reduction for e = 2 (mod 4)

**Status:** computer-assisted mathematical proof of a necessary condition for the
original H2 residual family; not a complete proof of H2, and not Lean-kernel
verified. No upper cutoff on a or e or on the actual prime factors is assumed.

## Statement

Let a,e be positive integers, e >= 41, e = 2 (mod 4). Let P be a finite set of
distinct odd primes excluding 5, and suppose

    (2^a+1)(5^e+1) prod_{p in P}(p+1)
       = 2^(a+1) 5^e prod_{p in P} p.                     (E)

Assume the original H2 restrictions on a: a mod 6 is neither 3 nor 5, and
v_2(a) is not 2,3,...,19 (these are only some of H2's restrictions).

Then necessarily

    a = 2 (mod 4), 5 does not divide a/2, a >= 10;
    there exists exactly one b in P with b = 2 (mod 3), and
    b in {11,23,29,47,59}.

In fact a=10 is excluded by 5 not dividing a/2; the stated lower bound 10 is
chosen for the certificate comparison. No claim is made about odd e or e = 4
(mod 8), nor that any of the five remaining b values can occur in an actual
solution.

The exact unchanged H2 statement is in the upstream reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean (definition H2).

## 1. Prime graph and forced source

Every ordinary odd prime q != 5 appears on the left of (E) at most once
(counting multiplicities), and occurs there exactly once if q is in P.
Consequently q|p+1 for p in P implies q in P, and q has at most one parent
p in P. All such edges descend: p >= 2q-1 > q. Every prime sourced by
2^a+1 or 5^e+1 has no parent in P.

Since e = 2 (mod 4), 5^e = -1 (mod 13), so 13 is sourced by 5^e+1.
Thus 13,7 belong to P, and 13 has no parent, while the only parent of 7
is 13. (The ordinary prime descendants of 13 are exactly 7.)

At most one prime b in P is 2 (mod 3), because any such p produces a factor
3 in p+1 and the total ordinary multiplicity of 3 is at most one.
If b exists, its successor 3 belongs to P, and b is its unique parent.

Let C consist of b and all its ancestors in P, or be empty if there is no b.
The set C is a chain (unique parents); G=P\C is closed under ordinary
successors, since any parent of a vertex in C is also in C.
Both 7 and 13 remain in G. Neither 3 nor 13 has a parent in G, and every
p in G is either 3 or 1 (mod 3).

For a chain starting at b, p_parent-1 >= 2(p-1), hence

    log prod_{p in C}(1+1/p) <= sum_{p in C} 1/p <= 2/(b-1).    (C)

If b is sourced, C={b} and the sharper bound 1/b applies.

## 2. Certified upper bound for G, including all primes above the cutoff

Fix B=100000. In any finite support S with the conditions just established
for G, define x_p=1 if p is in S and p<=B, otherwise 0.

Enumerate eligible primes recursively in increasing order. A prime is
eligible only if its ordinary successors have exponent one, each successor
is already eligible, and their recursively generated descendant sets are
pairwise disjoint. Delete primes whose proper descendants include a
parentless vertex (3 or 13). Closure and unique parents prove that all primes
in S up to B are among these eligible primes. The enumeration yields 371
eligible primes. The same argument applies to S=P when b is a fixed prime
<=B, allowing the single exceptional residue b=2 mod 3 and requiring only
13 to be parentless.

Write ch(p) for the ordinary successors of an eligible prime. The exact
constraints are

    sum_{p:q in ch(p)} x_p <= x_q

for each eligible q; forced vertices have x=1.

Every vertex p>B can be followed downwards to a first small vertex q<=B
or to a terminal leaf ell>B. In the first case q has no parent within the
cutoff and cannot be parentless in the entire support. The large ancestors
of q form a chain starting with r>B, contributing at most 2/(r-1)<=2/B
to the reciprocal sum. Over all small vertices this bound is counted by

    R = sum_{q not declared parentless} x_q
          - sum_p |ch(p)| x_p.

The equality counts small roots because every small vertex has at most
one small parent; no child can be a declared parentless vertex. In the
second case ell+1=2^h*5^t for h>=1,t>=0. All large leaves are 1 mod 3,
because the exceptional prime (if any) lies below B. Therefore h+t is odd.
Their ancestor chain has reciprocal sum at most 2/(ell-1)<=4/(ell+1).
Summing even over composite candidates and allowing double counting gives

    T = 4 sum_{h>=1,t>=0,h+t odd,2^h*5^t>B} 1/(2^h*5^t)
      = 271369/1152000000.

The sum is exact: for each t with 2*5^t<=B, take the first h satisfying
the size and parity constraints, and sum the geometric series of ratio 1/4.
For all remaining t, sum h first (2/3 for even t, 1/3 for odd t),
then sum the t-series in pairs, with ratio 1/25.

Thus for the full, arbitrarily large support,

    log prod_{p in S}(1+1/p)
        <= sum_{p<=B} x_p log(1+1/p) + (2/B)R + T.       (U)

There is no assumption of complete root chains inside the cutoff.

## 3. Exact rational finite certificate

Let D=10^10 and let
    w_p = ceil(D * sum_{i=1}^5 (-1)^(i+1)/(i*p^i))
          + (2D/B)(1_{p not declared parentless} - |ch(p)|).
The alternating logarithm series proves that the finite part of (U) is
at most sum w_p*x_p / D. The frontier correction is exact.

For each graph constraint choose a nonnegative integer multiplier y_q.
Then, for every feasible binary assignment,

    sum_p w_p*x_p
       <= sum_p (w_p + y_p - sum_{q in ch(p)} y_q)*x_p.

Bound every unforced term by its nonnegative part and every forced term by
its coefficient. This certificate is valid for **every** feasible assignment,
regardless of how the multipliers were found. The attached JSON contains
the nonnegative integers. A standard-library-only independent verifier
reconstructs all primes, descendant sets, integer weights and residual
coefficients, verifies the exact geometric tail, and checks the rational
comparisons. No LP solver or floating-point arithmetic is needed to validate
the inequalities (floats are used solely for printing).

For S=G, with 7,13 forced and 3,13 declared parentless, the resulting bound
including the infinite tail is

    U0 = 493005868609 / 720000000000
       = 0.684730373068... .

## 4. Comparison with the exact balance

Equation (E) implies
    F(P) = prod_{p in P}(1+1/p)
         = 2^(a+1)/(2^a+1) * 5^e/(5^e+1).
It increases with both a and e. For R>=1 define
    L(R)=2 sum_{i=0}^5 ((R-1)/(R+1))^(2i+1)/(2i+1).
The atanh series proves L(R)<=log R. Define L7,L10 by using
R=F_required(7,41), F_required(10,41), respectively.
Their values are 0.685364947083... and 0.692170989609... .
All inequalities below use exact rational L7 and L10.

If a>=7 and b is absent, U0<L7 is impossible.
If a is odd, 3|2^a+1 excludes b, so no odd a>=7 is possible.
For smaller odd a, a=3,5 violate the original mod-6 restrictions.
For a=1, 3 is sourced and p=3 alone costs v2(3+1)=2>a in the
2-adic budget sum_{p in P} v2(p+1)=a; this identity follows from (E)
since v2(5^e+1)=1.

If 4|a then 2^a+1 is 2 mod 3 and 5 does not divide it. Its prime
factorization forces a source b=2 mod 3. Thus C={b}.
The original dyadic exclusions imply v2(a)>=20.
Since the multiplicative order of 2 modulo b divides 2a but not a,
2^(v2(a)+1) divides b-1, so b>=2^21+1. In this case
    log F(P) <= U0+1/(2^21+1) < L7,
again impossible (a>=2^20).

It follows that a=2 mod 4. If 5|a/2, then a/10 is odd and
41|2^10+1|2^a+1. The forced prime 41 supplies 7 through 41+1=42,
but 13 already supplies 7. This repeats an ordinary prime, contradiction.
The case a=2 is impossible since 13 and 7 cost 1+3=4>a in the 2-adic
budget; a=6 is impossible since 13 divides both 2^6+1 and 5^e+1.
Therefore a>=10.

For b>=270, (C) gives
    log F(P) <= U0+2/269 < L10.
So b<=269. Exact trial-division enumeration of the possible b up to this
limit, with all their descendants and no repeated vertices or collision
with the forced 13->7 chain, leaves exactly
    11,23,29,47,59,113,149,191,227,239.
A descendant collision with 7 or 13 is impossible because 13 is parentless
and the only parent of 7 is 13. All descendants of b must lie below b.

For each of b=113,149,191,227,239, run the same certificate on S=P,
requiring 3,7,13,b and declaring 13 parentless; the respective exact
upper bounds have denominator 720000000000 and numerators

    113: 470249658409
    149: 498329394817
    191: 496945008697
    227: 467251591081
    239: 496342923601.

Each is strictly less than L10, including b=149, whose rational margin
exceeds 4683/100000000. This excludes all five values and proves the stated
necessary condition.

## 5. Scope and reproducibility

Run `python -I -S erdos1052_e2mod4_verify.py` with the accompanying JSON in
the same directory. The result ends with
`ERDOS1052_E2MOD4_EXACT_GLOBAL_CERTIFICATE_ACCEPTED`.

The graph and infinite-tail arguments above are ordinary mathematical
proofs. The finite certificate is exactly checked by Python, not by Lean.
It does not establish the desired uniform bound on a in the five surviving
exceptional-prime cases, nor the other e residue classes. This is not an
official H2 submission or a proof of the Erdős problem.
