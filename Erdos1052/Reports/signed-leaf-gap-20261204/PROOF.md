# Exact second-leaf position in a pure signed quotient (2026-12-04)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Original H2 OPEN. Start ledger blob 4359c558e4143118c654ff1d6c3b4ca85a914378; source pointer, verification/workflow, exact saved target b4cacd7f1dd8fc29de375938c713eb77fdb3a623, entropy packet and prior signed-charge-cores and pure-signed-quotient proofs checked. The latter is the input of this extension, not recounted as new. No exhaustive reproof of archive or literature-priority claim.

## Domain
Use exact balance E and odd-e H2, a=2s, 3 and 5 not dividing s. As in [prior proof](../pure-signed-quotient-20261204/PROOF.md) (blob 9887df8a8455c6e593ddae68e870a50975a150c7), C_d denotes the five-bearing signed factor for d|s. Consider genuine pure quotient Q=C_t/C_d, d|t|s, t>d, d>=7, all ordinary descendants have v5(p+1)=0. Inherited results: h=(d+1)/2 is a prime with h=1 mod60; actual Mersenne leaf L=2^h-1; j initial exact doubling ancestor edges (p_i=1+2^i(L-1)), 5<=j<=h-2. There exists another Mersenne leaf with exponent <=d. These are conditional on existence of a genuine pure quotient. Let u be the least exponent of another leaf (distinct from h). All pure ordinary leaves have distinct odd prime exponents, u>=h+6. No size/number of leaves, roots or vertices cap, no bound on t. Set x=2^(1-h), y=2^(-h-j), A=1+x+x^2/2, 0<x<=1/4096, 0<y<=x/64. Exact abundance of Q's forest F=A/f_t, where 1-x^3/2<=f_t<=1+x^3/2+x^6/8. Partition into disjoint leaf-to-ancestor paths with the first path following L through all ancestors. Call its full product F1 and the product of all remaining paths F2. The prior path telescoping and first non-doubling multiplier>=8 give
    1/(1-x+y) <= F1 <= 1/(1-x+3y/4).
All other path products are at most 1/(1-2^(1-v)) for their distinct prime leaf exponents v.

## Theorem
Either (i) j is odd, 5<=j<=h-4, u=h+j+1, or (ii) j=h-3, u=d=2h-1. In case (ii) d must itself be prime and 2^d-1 prime. In particular if d is composite, (i) is necessary, with no bound on t or forest size. Thus a pure residual for a specified denominator d can be excluded for ALL t by a finite certificate, not by testing candidate numerator exponents.

Proof:
1. Upper bound: F2 <= A(1-x+y)/(1-x^3/2). Expand
    A(1-x+y)(1-y)
    = 1-x^2/2-x^3/2 + y(x+x^2+x^3/2) - y^2 A.
Since x+x^2+x^3/2<=2x and y<=x/64, this is <=1-15x^2/32<1-x^3/2. Hence F2<1/(1-y). The leaf at u alone contributes 1/(1-2^-u), so u>h+j. This uses actual disjointness; no duplicate contribution.
2. If j<=h-5 and u>=h+j+2, the sum of the geometric path parameters of all other leaves is <=2y/3 (distinct odd exponents, spacing >=2). Hence F2<=1/(1-2y/3). But
    A(1-x+3y/4)(1-2y/3)
    >=1-x^2/2-x^3/2+y/12-y^2
    >=1-x^2/2-x^3/2+y/13
    >=1+(3/26)x^2-x^3/2
    >1+x^3/2+x^6/8.
Here A>=1, A<=2, y<=1/156, y>=8x^2; last strict inequality follows from x<=1/4096. Since F2>=A(1-x+3y/4)/(1+x^3/2+x^6/8), contradiction. Thus u=h+j+1. Both u,h odd imply j odd. In particular even j<=h-5 impossible.
3. If j=h-4 (odd), u>h+j and u odd. If u>=h+j+3 the geometric sum is <=y/3. Now
    A(1-x+3y/4)(1-y/3)
    >=1-x^2/2-x^3/2+5y/12-y^2
    >=1-x^2/2-x^3/2+y/3
    >1+x^3/2+x^6/8
because y=4x^2 and y<=1/12. Same contradiction. Thus u=h+j+1 also here.
4. NEW algebraic endpoint exclusion: j=h-2 cannot occur. Then p_(h-2)=2^(2h-2)-2^(h-1)+1=z^2-z+1, z=2^(h-1)=v^5, v=2^((h-1)/5)>=2 since h=1 mod60. Exact identity
    v^10-v^5+1=(v^2-v+1)(v^8+v^7-v^5-v^4-v^3+v+1).
The first factor is >1 and smaller than p_(h-2), hence this mandatory prime is composite. This is an all-h proof, not a modulus sieve.
5. The only remaining j=h-3 is even. Since u>h+j=2h-3, u odd, and inherited u<=d, necessarily u=d. This proves the theorem.

## Terminating all-numerator exclusion test
Given d, check inherited conditions (h prime, h=1 mod60, 2^h-1 prime). Enumerate finite u in [h+6,d] with 2^u-1 prime. If u<d, set j=u-h-1; if u=d, set j=h-3. Retain only the two cases in the theorem and require every p_i, 0<=i<=j, prime. Primality is decidable (trial division suffices; Lucas-Lehmer for Mersenne primes at prime exponents). If no pair remains, no genuine pure quotient C_t/C_d can exist for ANY proper odd multiple t of d in an actual H2 balance. This closes the zero-charge residual for that denominator, even when t, branching, and leaf count are unlimited. The test does not imply all d fail, nor that d_C is bounded. For the inherited charge-core d_C, failure of this test at d_C forces d_C=s, but does not bound s.

## Limitations
The pure signed quotient direction is only one branch of the odd-e case, and d_C=s with unrestricted charge-bearing root orders remains possible. Neither bounded-X diffuse forests nor unbounded X nor even e are excluded. No uniform bound on a,e,X has been established. No progress percentage increased. This is a structural exclusion criterion, not a new solution or a finite congruence sweep over t. Exact arithmetic regressions are not the proof. The previously observed entropy-packet CI has now completed successfully on its exact commit; separate arithmetic candidates here are not formalizations of the full forest theorem.
