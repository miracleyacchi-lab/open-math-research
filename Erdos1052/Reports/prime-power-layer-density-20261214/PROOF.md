# Uniform prime-power layer obstruction for the five-source forest
2026-12-14 JST. Paper-level (M), arithmetic replay (C), original H2 OPEN (O).

## Exact scope and theorem
Let n=2^a 5^e prod_(p in P) p be an actual unitary perfect number, P distinct odd primes excluding 5, a>=1, e>=2, 8 not dividing e. Thus
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.
The official target has additional exclusions, all retained when applying the result. Write e=b*u, b in {1,2,4}, u odd. Ordinary edges p->r when r divides p+1; each ordinary prime has exactly one supply, from a source or a larger ordinary prime. The disjoint forest attached to 5^e+1 splits into disjoint packets Q_d=Phi_(2d)(5^b) (d|u), taking the odd part of Q_1. All packets are nonempty. Denote their leaf counts by L_d, L5=sum L_d. B3=v3(n)-v3(2^a+1)-v3(5^e+1) is in {0,1}; it is the ordinary-vertex 3-supply budget, and is zero if a or e is odd.

THEOREM:
L5 >= tau(u) + sum_(q|u, q=1 mod4) floor((v_q(u)-1)/4)
              + sum_(q|u, q=3 mod4) floor(v_q(u)/2) - B3.
No restriction on internal exceptions K5, path length, number of ordinary primes, or prime magnitude. All sums over distinct odd primes. This strengthens the previously recorded K5+L5 >= tau(u)+Omega(u)-omega(u) in a different direction: repeated prime layers force actual surplus leaves or residual 3 supply even with unbounded internal exceptions.

## 1. Packet and normalized unit
For an odd prime q and j>=1 put t=v2(q-1), z=q^(j-1), m=b*z, x=5^m, s=1+v2(b)+t.
Q=Q_(q^j)=(x^q+1)/(x+1).
Q-1=x*(x-1)*sum_(i=0)^((q-3)/2) x^(2i), so v5(Q-1)=m and v2(Q-1)=s by LTE. Write T=(Q-1)/2^s, odd and divisible by 5^m.
Q=1 mod3 in actual E: if e even x=1 mod3 and the alternating sum is 1; if e odd 3 is already supplied by Q_1=6, so no further 3 divisor and no ordinary prime 2 mod3 (which would supply 3).
If L_(q^j)=1, Q must be prime and its forest a single path. The first s prime rows are p_i=1+(Q-1)/2^i, 0<=i<s, as preceding rows have exactly one factor 2, no factor 5, and a unique nonempty ordinary child. At the final row p0=1+2T, we have p0=1 mod3 and p0=1 mod5^m.

## 2. Exact two-adic isometry
For fixed q,b allow arbitrary positive odd z. For distinct z,z', k=v2(z-z'), c=v2(b), LTE gives v2(x-x')=2+c+k. Put U(x)=sum x^(2i)/2^(t-1), over 0<=i<(q-1)/2.
Writing q-1=2^t*w, w odd, factor U as
(prod_(r=1)^(t-1) (1+x^(2^r))/2) * sum_(i=0)^(w-1) x^(2^t*i).
Each normalized factor is odd; its difference at x,x' is divisible by 2^v2(x-x') (use LTE on the power differences and divide by 2). The same is true of the odd-length sum and hence of U.
T(z)=x*((x-1)/2^(2+c))*U(x). The middle normalized factor changes with exact valuation k, whereas the other factors change with valuation >=k+2+c and are odd. Therefore v2(T(z)-T(z'))=v2(z-z').
In particular T induces a bijection on odd residues modulo 2^k, respecting all nested congruence classes.

## 3. A four-layer obstruction, uniformly for q=1 mod4
Here t>=2. Powers q^(j-1) traverse, in every four consecutive j, exactly the four residues 1 mod 2^t modulo 2^(t+2); this follows from v2(q^r-1)=t+v2(r). The isometry sends them to all four lifts modulo 2^(t+2) of c0=T(1) mod 2^t.
We prove that at least one lift of ANY odd c0 mod2^t is forbidden for one-leaf paths when j>=2, unless a residual unit of 3 is used.

Start with p0=1+2T, T=c0 mod2^t, hence a fixed odd class modulo 2^(t+1). Symbolically follow the unique-child operation p -> (p+1)/(2^h 5^w), h=v2(p+1), w=v5(p+1). Track the remaining dyadic precision R=t+1-H, H the sum of previous h. Track a virtual rational r starting at 1, and update r -> (r+1)/(2^h5^w), w=v5(r+1). We have 0<r<=1 and r=A/2^H for an integer 0<A<=2^H; the denominator is a power of 2 because the exact 5 factor was removed. At every row before the final chosen row H<=t and w<=floor(H/2) since 5^(floor(H/2)+1)>2^(H+1). The strictly increasing H implies total W<=sum_(H=0)^t floor(H/2)=floor(t^2/4)=B. Since j>=2, m>=q>=2^t+1>B, the actual and virtual 5-adic computations coincide at every selected row: p-r divisible by 5^(m-W_previous) in Z_5; the precision remaining is strictly greater than w.

If p+1 is nonzero modulo 2^R, h<R is fixed, and the child class ranges over a full coset modulo 2^(R-h). If h+w is even, stop; otherwise proceed with reduced precision. If p+1 is zero modulo 2^R, choose h=R or R+1 so h+w is even, imposing p=2^h-1 mod2^(h+1). Because previous affine maps were bijections of the relevant 2-adic cosets, this choice requires refining the initial class by at most two bits (H+h+1<=t+3 for p0, hence T precision <=t+2). In every case the algorithm stops by R=1, fixes one lift (or a coarser class), has total H<=t+2, W<=B, all preceding h+w odd, and final h+w even.

No premature leaf can interrupt these rows: Q-1>=5^m and p0>5^m/2^(s-1). For t>=2, 2^t+1-floor(t^2/4)>=t+2 (elementary induction), hence 5^(m-B)>=5^(t+2)>2^(2t+4). Since s<=t+3, p0>2^(t+2)5^B, greater than the product of all selected multipliers. Each selected row has odd quotient greater than 1. If the forest really has one leaf, the quotient is its ordinary prime child. From p0=1 mod3, each preceding odd h+w preserves residue 1 modulo 3, whereas at the selected even h+w the child is 2 mod3, and therefore its successor factor supplies 3. (It cannot be 5, whose complete valuation was removed.) This is charged to B3, or impossible if B3=0. Thus in any four consecutive j>=2 at least one packet requires surplus leaf or residual 3 supply.

## 4. q=3 mod4 and global allocation
For q=3 mod4, t=1, z alternates 1,3 mod4; the isometry makes T alternate between the two odd residues modulo4. T=1 mod4 gives p0=3 mod8 and p0=1 mod5, so h=2,w=0. The unique ordinary child exists because T>=5 and p0>4, and is 2 mod3, again using a residual unit of 3. Every two layers include this obstruction.
The packet forests are disjoint, so select floor((v_q(u)-1)/4) obstructed layers for q=1 mod4 and floor(v_q(u)/2) for q=3 mod4; each either has L_d>=2 or contains a distinct supplier of 3. At most B3 suppliers in all. Sum L_d-1 over all d|u to obtain the theorem.

In particular if B3=0 and L5=tau(u), every q=1 mod4 has v_q(u)<=4, and every q=3 mod4 has v_q(u)<=1. More generally Omega(u)-omega(u)<=4*(L5-tau(u)+B3)+3*# {q|u:q=1 mod4}. These are actual leaf-only obstructions, not an absolute leaf bound. Squarefree oddparts and prime exponents remain unbounded by this result.

## Audit and limitations
Prior forced-packet-paths-20261214 proves the initial pure rows and the T=1 mod4 test; this report credits those and extends the test through arbitrary subsequent resets, using the exact isometry and two-bit coset refinement. The previous q=3 mod4 alternating obstruction is not claimed new. Targeted ledger retrieval (blob 18cf8410e12acc3f2c301922d9aecd63fcd635d9, 6005 lines) and official H2/R2 children checked; not a full independent reproof of every archived report or world priority claim.
Local Python exact replay twice byte-identical: 111072 isometry comparisons, 4094 virtual cosets (synthetic CRT labels), 432 actual exponent-layer windows, 84 alternating cases, 72 size checks. No assertion of primality for synthetic labels. Universal result relies on proof, not finite tests. No Lean/kernel check, official submission, or closure; no absolute a/e/L/K bound and no general fixed-e finiteness. Both e parities; only single-five domain with 8 not dividing e. Prior PR #169273 merged Dec 5; no change to upstream proof/lease.
