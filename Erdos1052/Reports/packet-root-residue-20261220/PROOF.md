# Binary packet root residues and a moving-hub incidence bound (2026-12-20 JST)

Status M/C: elementary paper-level results and exact arithmetic regressions; not Lean checked, not an official proof, no absolute exponent bound. Based on main c47b148dbdaca0e5167b77da283095be52876767, prior source-polynomial-identity-20261216 and incoherent-period-budget-20261216. Official parent R3.H2 and R2.H1/R2.H2 are not closed here. The odd-a stratum is only one part of the parent, and has even e. No claim of exhaustive literature priority.

## 1. Moving repeated bases

Let n be unitary perfect, a=v2(n) odd, v3(n)=1. Thus product over exact prime powers (p^f+1)=2n. Let R be the repeated odd prime bases, R3={r in R:r=3 mod8}, Rminus={r in R:r=2 mod3}. Every odd exponent-one prime p other than 3 is 1 mod3: 2^a+1 already supplies the full 3 valuation. The binary source has odd prime divisors p with ord_p(2)=2c, c odd. Write p-1=2cm; Euler's criterion gives (2/p)=(-1)^m, so by the supplementary law p=1 or 3 mod8.

For each odd d|a write Q_d=Phi_(2d)(2)=product_{u|d}(2^u+1)^mu(d/u). The identity follows by Mobius inversion. Q_d>1 (each complex primitive root has distance >1 from 2). For squarefree d>1, Q_d=3 mod8: all u>=3 terms are 1 mod8 and the u=1 term has exponent +/-1. Thus at least one prime divisor p=3 mod8. It is not 3, because Q_1=3 and the exact source valuation at 3 is one. If this p is ordinary (exponent one), h=v2(p+1)=2; p=1 mod3, so p+1=2 mod3. Every ordinary odd child is 1 mod3 and 3 cannot divide p+1. Therefore some r in Rminus divides p+1, and the sum of such valuations is odd and positive.

An ordinary p occurs in at most one packet by exact valuation. A repeated r in R3 may occur in several packets, but write c=ord_r(2)/2 if this is odd and integral. Then r does not divide c, since c|(r-1)/2. For odd d:
v_r(Q_d)=0 if c does not divide d; for d=c it equals V=v_r(2^c+1); for d=c*r^j (j>=1) it is 1; otherwise it is zero. Indeed, write d=ck and sum mu(k/v)(V+v_r(v)) over v|k using LTE; the constant term survives only k=1 and the valuation term survives exactly a positive power of r. If ord_r(2) is not twice an odd integer, no packet is divisible by r. Hence r can serve at most one squarefree d, plus one more if r|a.

Let J count ordinary binary-source primes p=3 mod8 distinct from 3, and W=sum over these p of sum_{r in Rminus}v_r(p+1). The preceding proof establishes, for arbitrary moving repeated bases,
2^omega(a)-1 <= |R3|+|R3 intersect primeFactors(a)|+J <= |R3|+|R3 intersect primeFactors(a)|+W.
No bound on the number of repeated bases, exponent sizes, trees or leaves was assumed. If all repeated bases are 1,7,13 mod24, both R3 and Rminus are empty. Then a=1, and the exact factors 2,3 already have abundance product 2, so n=6. Thus no other unitary perfect number in this residue-restricted family exists. This does not close the unrestricted upper R1.H2.

## 2. Sole repeated odd base 5, odd a

The 5-adic exponent is even because 3 is already supplied by the binary source and 5^e+1 cannot be divisible by 3. Also 5 does not divide 2^a+1. The binary packets are squarefree, pairwise coprime, and their prime factors are distinct ordinary roots; Q_1=3. Each p!=3 has p=1 mod3 and the exact row p+1=2^h 5^w product(ordinary children) gives h+w odd. In particular every nontrivial squarefree packet supplies a distinct true root p=3 mod8 with h=2 and w odd >=1. Thus J>=2^omega(a)-1 and binary five-charge X>=J, with charge at the true roots, not just somewhere below them.

For d>1 odd set f=d/rad(d), k=omega(d), chi(x)=1 for x=1 mod4, -1 for x=3 mod4. In Mobius inversion the contributing u=f*v, v|rad(d). Since 2^u+1=3 or 4=3^2 mod5 according as chi(u)=1 or -1, and the Mobius coefficients sum to zero, we obtain
Q_d=3^S mod5, S=-chi(f)*product_{q|d}(chi(q)-1)/2.
Also Q_d=3 mod8 for squarefree d, and 1 mod8 otherwise. If squarefree d>1 has a prime packet, its sole root has h=2, w odd >=1, so Q_d=4 mod5. The displayed formula gives 4 only when d is a product of exactly two distinct primes both 3 mod4. Consequently every other nontrivial squarefree packet is composite. Let k3=count of prime divisors of a that are 3 mod4. The binary true root count (including 3) therefore satisfies
R2 >= tau(a)+2^omega(a)-1-binomial(k3,2).
Every tree has a leaf, so this is also a lower bound on L2, not an upper bound.

For d=q^i r^j with q,r distinct odd primes both 3 mod4 and f=d/(qr), write x=2^f. Then Q_d=(x+1)(x^(qr)+1)/((x^q+1)(x^r+1)). All denominator factors are coprime to 5. If d is not squarefree, its singleton root would have h=1 and positive even w. With order_25(2)=20, the finite exhaustive residue table for q,r in {3,7,11,19} mod20 and f a unit mod20 shows 25|Q_d+1 iff {q mod20,r mod20}={11,19}. Outside that pair, v5=1, excluding a singleton. For squarefree rank two, use order_125(2)=100, f=1, the 20 possible classes each for q,r: among 400 ordered class pairs, 350 give v5=1, 40 give v5=2, 10 give v5>=3. The 40 classes of exactly two exclude singleton by the odd-w condition. The last ten are not decided here. These are residue classes, not UPN examples or probabilities.

## 3. Application to the preceding polynomial-identity obstruction

Use the exact odd-a setting, normalization, and selected-row/repeated-word notation of incoherent-period-budget-20261216 (including its e=4 mod8 and fixed-tree inputs, not independently proved here). Let resolution A>=max(4,X), K'=individual marks+sum(period length+1), H0=unselected own height, T=(A*max(1,K'))^K'. Previous coherent cancellation shows that under an exact symbolic identity all incoherent blocks are pure (five-charge W=0), repetitions k_j>A, period height H_j<a/A. Previous cyclotomic transfer assigns each group d|gcd(a,t) to one representative true root p_d. Every other prime in that group divides an incoherent M_j-1 in that tree. Consequently a root of half-order d0>=a/(2A) cannot be a nonrepresentative root: its order 2d0>=a/A>H_j. Under exact source squarefreeness every prime of Q_d0 has order 2d0 (a nonprimitive ramified factor would already occur in its lower packet, contrary to exact source valuation). All roots of one Q_d0 map to the same group. Therefore ANY composite packet Q_d0 with d0>=a/(2A) excludes identity, not only the primitive packet.

The residue results above give this exclusion in particular for:
* squarefree a>1 other than the product of two primes both 3 mod4;
* any a with a prime divisor q>=a/(2A), since Q_q composite;
* a with d=rad(a)>1 in the proved composite classes and a/rad(a)<=2A;
* high-index rank-two nonsquarefree packets in the mod25 excluded classes, or squarefree rank-two packets in the exact-v5=2 classes.

In these cases the inherited nonidentity inequality applies to arbitrary selected mixed/even/odd periods:
a <= 2T[2H0+2X log2(5)+2K'+log2(3)+3T+4].
For H0=0, fixed K'>=1 and A=max(4,X), this gives a=O_{K'}((X+1)^(2K')). It supplies no bound on X, K', H0 or a in general. Prior prime-index obstructions already exist; no novelty claimed for those special cases alone. The new residue/root incidence lemma does not require these representation conditions.

## 4. Audit and remaining gaps

Both exact checkers are finite arithmetic regressions only; check.py builds integer packets by divisor recurrence and checks ramified valuations; replay.js uses modular Mobius inversion and checks numerator divisibility independently. Executed twice each with identical counts: 1001 exact packets, 1000 modular comparisons; 128 mod25 classes (112 v5=1,16 >=2); 400 mod125 classes (350 v5=1,40 =2,10 >=3); 45045 valuation checks, 11 ramified. No actual new UPN found. No Lean or official checker run. No unconditional bound of leaves, internal exceptions, transfer X or a. Even a and unrestricted moving residue classes remain. The source-polynomial consequences depend on the prior paper proofs, not kernel certification. The current ledger already exceeds the storage guard's 2 MiB total changed-blob cap, which is not waived by its append-only exception; leave it unchanged and keep this immutable report instead.

Sources:
- https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- https://github.com/lefttosolve2/open-math-agents/pull/169273 (merged reduction, not proofs of both children).
- https://github.com/miracleyacchi-lab/open-math-research/tree/e4fb25b444c7b2771a46df9f77d912e2618c4a7c/Erdos1052/Reports/incoherent-period-budget-20261216
- https://github.com/miracleyacchi-lab/open-math-research/tree/3db2ca586dbc110f33cc4e854b32c9d503991f60/Erdos1052/Reports/source-polynomial-identity-20261216
