# Dyadic inverse-packet branching (2026-12-15 JST)

Status M (elementary paper proof) + C (two independent arithmetic replays). No Lean/kernel/checker or official closure. Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2; children R2.H1 and R2.H2. Starting main 1fad4a2ff5f735cf8705dba130532a46078754f0; prior report disjoint-supplier-obstructions-20261215 at 7662e84f1c13aafb102967847c27b6cefa290942. This result does not require the previous abundance-tail or defect assumptions.

## 1. General dyadic lemma

Write an even positive binary exponent as a=2^v 3^k m, v>=1, k>=1, gcd(m,6)=1. For 1<=j<=k and d|m with omega(d) odd (omega counts distinct prime factors), let Q=Phi_{2*3^j*d}(2^(2^v)). Put s=d/rad(d), t=2^v*3^(j-1)*s. Then

    Q = product_{z|d} (2^(2*c*z)-2^(c*z)+1)^mu(d/z), c=2^v*3^(j-1),
    Q = 1+2^t (mod 2^(t+2)), Q = 1 (mod 5).

Indeed cyclotomic substitution for gcd(z,6)=1 followed by Moebius inversion proves the displayed identity. The smallest z with nonzero mu(d/z) is s and its exponent is -1. Any other nonzero term has z>=5s. Since t>=2, modulo 2^(t+2) the factor at s is 1-2^t and its inverse is 1+2^t; all others are 1. Modulo 5, 2^(c*z) is constant for odd z: -1 when v=1 and 1 when v>=2. Thus every polynomial factor is 3 or 1, respectively, and the exponents sum to zero (d>1). All inverses used are units in the respective rings.

## 2. Actual forests and the repeated-base charge

Let n be any unitary perfect number, a=v2(n) as above. Write R for odd primes with exponent >=2 and use all odd exponent-one primes as ordinary vertices. Exact balance prod(p^f+1)=2n makes every ordinary vertex have exactly one supplier, counting source numerators and ordinary p+1. Ordinary children are strictly smaller, so root subtrees are finite and disjoint. The selected Q factors occur in the cyclotomic factorization of 2^a+1; distinct factors cannot share an ordinary prime. A packet consists of its ordinary roots and all their ordinary descendants. Define C as the sum of v_r(Q) and v_r(p+1) over selected Q, their ordinary vertices p, and r in R other than 5. By exact balance and disjoint ownership, C<=sum_{r in R, r!=5} v_r(n). A packet is dirty if its contribution to C is positive. There are at most C dirty packets. A clean Q is a product of distinct ordinary primes (5 cannot divide Q).

Claim: every clean packet not containing the ordinary vertex 3 has at least two leaves. If it had at most one, Q>1 would imply exactly one root p=Q and its whole subtree would be a single path. Any ordinary p in this packet is 1 mod 3: it is not 3; if it were 2 mod 3, p+1 would supply 3, which is either an ordinary descendant or a repeated-base charge, both excluded. Start with p=Q and go down. Until step i=t-1, each p_i=1+(Q-1)/2^i is 1 mod 4 and 1 mod 5. Its numerator has exactly one factor 2 and no 5, and no other repeated factor by cleanliness. Since p_i>1, it must have a child, and the single-path assumption forces p_(i+1)=(p_i+1)/2. The starting congruence guarantees integrality. At i=t-1, p_i=3 mod 8 and 1 mod 5, so v2(p_i+1)=2 and v5(p_i+1)=0. All its odd factors are ordinary children, each 1 mod 3. Hence p_i+1=1 mod 3 from its factorization, but p_i=1 mod 3 implies p_i+1=2 mod 3. Contradiction. If 3 is ordinary it can occur in at most one packet, which, if clean, still has >=1 leaf. If 3 repeats, it is included in the charge. No parity restriction on other repeated exponents is used.

Let D(m)=#{d|m: omega(d) odd}, N=k D(m). Counting disjoint packets yields the unconditional inequality

    L+2 C >= 2N-1,
    L+2 sum_{r in R, r!=5} v_r(n) >= 2k D(m)-1.

This allows arbitrary repeated bases, their number, values and exponents. It is a lower bound, not a finite-ness theorem. Also 2D(m)=tau(m)-product_{q^f||m}(1-f), by counting divisors with sign (-1)^omega(d). No bound on leaf count, depth, charges, or source exponents was used.

## 3. Sole repeated base 5: strengthened closed-core branch

Suppose now a=18m, m odd, sole repeated odd base 5, e=v5(n)>=2. The previous disjoint-supplier-obstructions report proves gcd(m,15)=1, 4|e and forced binary roots 13,37,109 with closed descendants 7,19,11,3. In particular 3 belongs to the d=9 base packet, not any selected packet from section 1. Every selected packet is clean. Write e=b*u, b=2^v2(e), u odd. The binary factorization over divisors of 9m has 3*tau(m) factors. The d=1 factor is 5; d=3 is 13 and d=9 is 37*109. Since v5(2^a+1)=1 by LTE and gcd(m,5)=1, every other factor is a nonempty product of ordinary primes. They give at least 3*tau(m) ordinary roots in total. The five-source has at least tau(u) ordinary roots: its d=1 factor is 5^b+1 with exactly one 2 and a nontrivial odd part, and its other factors are odd >1, as in the preceding report. Each selected binary packet (j=1,2, omega(d) odd) supplies at least two leaves rather than the baseline one. Consequently

    L >= 3*tau(m)+tau(u)+2D(m)
      = 4*tau(m)+tau(u)-product_{q^f||m}(1-f).

For the exact original H2, e=4u>=41 and u odd>=11. If m=1 the forced ten-prime fifth-number core exhausts the binary valuation budget a=18; the five valuation then gives e=4 (preceding report), impossible. Hence m>1, u>1. tau(m),tau(u)>=2 and D(m)>=1, so L>=10. In particular L<=9 is impossible in this entire unbounded residue class a=18 mod 36. If L=10, necessarily m,u are primes: composite m has tau(m)>=3 and D(m)>=1, while composite u has tau(u)>=3. For the two selected factors Phi_{6m}(4), Phi_{18m}(4), exactly two leaves are then necessary. In each, either multiple roots or actual branching is required. This conclusion also applies to the 8|e sibling as the displayed general inequality (without asserting u>1 there). It does not bound L above, bound K, or bound a absolutely. It is stronger than the previous L>=8 but remains a partial result.

## 4. Reproducibility and limits

Run python3 check.py and node independent.js. Python uses modular Moebius inversion (2565 packet/chain cases) and divisor-count checks (800); JavaScript uses exact recursive cyclotomic division at the numerical argument and exact integer descent (297 packet/chain cases). These are independent tests of arithmetic identities, not a search for or verification of unknown UPNs. The general proof above covers arbitrary exponents. Source for exact balance and classical squarefree classification: S.W. Graham (1989), https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf . No external analytic theorem needed. Official definition: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . PR 169273 is a merged reduction, not a proof of its children. No official node closed. No comprehensive novelty audit or authenticated lease check. Large shared ledger left unchanged; this immutable report and LEDGER_ENTRY record the result.
