# Prime binary source descent and the 127-index obstruction (2026-12-15 JST)

Status: all-size elementary paper-level partial result. No absolute bound on a or H2 closure.

Let a=v2(n), e=v5(n), n=2^a 5^e prod P with P distinct ordinary odd primes outside 5, and let n be unitary perfect. Thus (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p. Every ordinary prime has exactly one supplier counted with multiplicity.

## 1. Prime source descent
If a>=4 and r=2^a+1 is prime then necessarily a=2^t, t>=2 (otherwise factor x^d+1 for an odd divisor d>1 of a). r is an ordinary prime dividing n. Put m=n/(2r). Then m has dyadic exponent a-1, the same e, and ordinary set P minus r. Since
  (1+2^-a)(1+1/r)=1+2^(-(a-1)),
the unitary abundances of n and m coincide, hence m is unitary perfect. If n satisfies the assigned H2, so does m: only the restrictions on a change. The new a'=a-1 is odd. Since a'>1, 3 divides 2^a'+1; 3 cannot divide a' because 9 would divide the source. Therefore t is odd (a'=2^t-1). Then a'=1 mod6. The divisors 5 and 7 cannot divide a', because 2^5+1=3*11 and 2^7+1=3*43, with 43->11->3 and 11->3, would repeat the source 3. Consequently all H2 restrictions on a' hold. All restrictions on e and the odd squareful part are unchanged. This proves that an absolute bound A_odd on the odd-a H2 branch implies a<=A_odd+1 in the prime binary source branch, with no primality assumption about untested Fermat numbers.

## 2. First-row obstruction
There must be at least three ordinary children of the prime r=2^a+1, not merely one or two. Its row is 2(2^(a-1)+1); it supplies 3 exactly once, is 5-free (a divisible by 4), and has additional ordinary children since 2^(a-1)+1>3. If there were precisely one additional child q, then q=(2^(a-1)+1)/3 would be prime. Its row satisfies q+1=(2^(a-1)+4)/3, so v2(q+1)=2 and v5(q+1)=0. All ordinary primes other than r and 3 are 1 mod3: a second prime 2 mod3 would give another supply of 3. The children of q cannot include either r or 3, so they are all 1 mod3. The row would then give q+1=1 mod3, contrary to q=1 mod3. This rules out the two-child case independently of the total charge, forest size, and e.

## 3. An explicit additional index exclusion
For any odd a with 127|a, the ordinary prime
  P0=56713727820156410577229101238628035243=(2^127+1)/3
is a true binary root, since 2^127+1 divides 2^a+1. Its row is divisible by 11, and 11+1=12 supplies 3, which already has a direct binary supply. This is impossible. The primality certificate is Lucas base 3 with complete factorization
 P0-1=2*3^2*7^2*19*43*73*127*337*5419*92737*649657*77158673929.
The factors are all prime by trial division; pow(3,P0-1,P0)=1, and gcd(pow(3,(P0-1)/q,P0)-1,P0)=1 for each distinct listed q. All these statements were verified by exact integer arithmetic. Hence 127 cannot divide any odd binary exponent in this regime, irrespective of the size of a.
In particular for a prime full binary numerator with a=2^t, 7|t is impossible because 127=2^7-1 divides 2^t-1, the exponent of the descended solution. The earlier odd-index <=100 collision exclusion also gives 3,5,11,23 not dividing t, through q=7,31,23,47 respectively (their orders of 2 are 3,5,11,23). t is odd, so gcd(t,2*3*5*7*11*23)=1. This is an all-size congruence restriction, not an absolute cap.

## 4. Remaining obstruction
Absolute A_odd is not known; composite binary source remains outside descent. Earlier small-leaf-packet-budget-20261215 bounds counts of index factors in terms of X, not magnitudes or X itself. The present proof does not imply any unconditional upper bound a<=A over all assigned H2. It has not been Lean checked, submitted as a solution, or exhaustively checked for priority.

Previous relevant research:
- source-packet-smooth-exclusion-20261215 (local source_bundle proof), odd a index primes <=100 excluded.
- fermat-rigidity / effective critical count report, prime-source zero-prefix case.
- small-leaf-packet-budget-20261215: https://github.com/miracleyacchi-lab/open-math-research/tree/77c28e82fb9a8eaa775d983f4576d576bb1e889c/Erdos1052/Reports/small-leaf-packet-budget-20261215.
