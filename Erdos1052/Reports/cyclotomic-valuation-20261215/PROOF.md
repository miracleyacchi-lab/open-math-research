# Exact cyclotomic 5-adic valuation and forced low-charge binary roots
2026-12-15 JST. Paper-level all-size result, with exact integer/rational modular regressions. It is a structural reduction, not an unconditional solution or absolute upper bound for official H2. No Lean verification or submission.

## 1. Setting

Let n=2^a 5^e prod_{p in P} p be an actual single-five unitary perfect integer, a,e>=1, with P distinct ordinary odd primes outside 5. The identity

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p

forces unique ordinary-prime supply of multiplicity one. Ordinary row p+1=2^h 5^w prod ordinary children, h>=1, w>=0. The ordinary primes form complete disjoint forests associated to the source numerators, and to disjoint multiplicative packets of either source. A leaf has no ordinary children. Let X be the incoming five charge from the binary source (direct five factor plus row charges), and Y the five-source ordinary dyadic mass. As previously, Y=floor(log_2 5^X) and the binary ordinary dyadic mass is a-Y.

Write a=b*u with b=2^t, u odd. For each d>1 dividing u, define

    Q_d=Phi_(2d)(2^b).

This divides the binary numerator via its cyclotomic factorization over divisors of u. For any ordinary true root p of Q_d, ord_p(2)=2bd: 2^(bd)=-1 mod p forces the dyadic part of the order to be 2b and odd part c|d. If c<d, p divides the earlier factor product for 2^(bc)+1 as well as Q_d, contrary to unique supply. Consequently h=1 for EVERY true root when t>=1. Q_d>5 when b>=2 by the primitive root product lower bound (2^b-1)^phi(d)>=9. In the t>=2 case the entire binary numerator is coprime to 5. In the t=1 case we will explicitly remove the packet's possible 5 factor.

Throughout phi denotes Euler's totient, mu the Möbius function, and v5 the exponent/valuation of 5. The 5-adic valuations below are on integers or rationals, not ordinary numerical approximations.

## 2. Two exact 5-adic identities for arbitrary cyclotomic indices

Let d>1, x in 1+5 Z_5, x!=1, k=v5(x-1)>=1, and P=phi(d). Define

    A_d(x)=prod_(s|d)(1+x^s)^mu(d/s),
    B_d(x)=Phi_d(x)/Phi_d(1).

For odd d, A_d(x)=Phi_(2d)(x). The second expression includes the usual limiting value Phi_d(1)=q for d=q^j a prime power, and 1 otherwise. Both A_d and B_d lie in 1+5 Z_5. We prove

    A_d(x) = 1+P(x-1)/2 mod 5^(k+v5(P)+1),
    B_d(x) = 1+P(x-1)/2 mod 5^(k+v5(P)+1).              (1)

In particular BOTH differences from 1 have valuation k+v5(P).

Proof: set z=log(x) in 5 Z_5, so v5(z)=k and z=x-1 mod 5^(k+1). We use only the usual convergent 5-adic log/exp series on 1+5 Z_5 and 5 Z_5; their inverse and additive identities follow from their formal identities and convergence. Define

    g(Z)=log((1+exp Z)/2),
    f(Z)=log((exp Z-1)/Z).

Both formal series start with Z/2. For g, the nth derivative at zero is in Z[1/2]: the first derivative is exp Z/(1+exp Z), and higher derivatives at 0 correspond to applying y*d/dy to y/(1+y) at y=1, whose denominators are powers of 2. Thus its nth coefficient has v5>=-v5(n!), and for n>=2 multiplying by z^n increases valuation to at least k+1 since v5(n!)<=(n-1)/4.

For f, expand log(1+h(Z)) with h(Z)=sum_(i>=1)Z^i/(i+1)!. The contribution to degree n from h^j/j is a sum over positive i_1+...+i_j=n of rational terms with denominator j prod (i_l+1)!. Hence the nth coefficient has

    v5 >= -floor(n/4)-floor(log_5 n).

This uses v5((i+1)!)<=i/4 and j<=n. For n>=2, nk-floor(n/4)-floor(log_5 n)>=k+1 (use floor(log_5 n)<=(n-1)/4). Both coefficient estimates also imply convergence at z.

Let J_n(d)=sum_(s|d)mu(d/s)s^n=prod_(q^r||d) q^(n(r-1))(q^n-1). Then J_1=P, and P divides J_n(d) for EVERY n>=1. The cancellation sum mu=0 gives

    log A_d(x)=sum_(s|d)mu(d/s)g(sz).
    log B_d(x)=sum_(s|d)mu(d/s)f(sz).

For the second equality, use x^s-1=s z * (exp(sz)-1)/(s z). The z factors cancel and prod s^mu=Phi_d(1); the remaining unit factors are each in 1+5Z_5. This also proves B_d is a 5-adic unit congruent to 1 even when Phi_d(1)=5. For A the constant 2 factors cancel. Every term of either log expression after degree 1 is its degree coefficient times J_n(d)z^n and hence divisible by 5^(k+v5(P)+1). Their common leading term is Pz/2. Its valuation is exactly k+v5(P), and replacing z by x-1 preserves the asserted precision. Exponentiating preserves this leading term because it has valuation >=1. This proves (1). The formal proof does not require any bounded d/phi or restrictions on its prime factors.

## 3. Arbitrary t>=2: one genuinely internal low-own-charge root in EVERY nonbase packet

Set x=2^b. Since b=2^t with t>=2, LTE on 16^(b/4)-1 gives v5(x-1)=1. Thus (1) yields the exact integer valuation

    m_d := v5(Q_d-1)=1+v5(phi(d)).                         (2)

The Fermat base 2^b+1 is coprime to 5 and is 2 mod3, so has an ordinary true root 2 mod3, supplying ordinary 3. Unique supply implies every label of every NONBASE packet is 1 mod3: no further ordinary prime can be 2 mod3 and 3 cannot occur again. For each true root h=1, its ordinary children all are 1 mod3, so h+w is odd and w is EVEN.

If every root had w>m_d, each p would be -1 mod 5^(m_d+1); their product Q_d is 1 mod5, so there are an even number and Q_d would be 1 mod 5^(m_d+1), contradicting (2). Therefore some root has

    0<=w<=M_d:=2 floor(m_d/2).

Crucially no root of charge w<=m_d can be a leaf. A leaf would be p=2*5^w-1, w>=1. Its exact order 2bd forces bd|(5^w-1); in particular d|(5^w-1). Since d is odd, d<=(5^w-1)/4<5^m_d/4. But phi(d) is positive even and divisible by 5^(m_d-1), so d>phi(d)>=2*5^(m_d-1)>5^m_d/4. Contradiction. Thus the selected root is internal. No restriction on d, its prime powers, dyadic t, or packet root count is used.

In particular, if 5 does not divide phi(d), then m_d=1 and selected root w=0, h=1, with at least one genuine ordinary child. This includes EVERY prime index q not 1 mod5 (including q=5 itself), and every odd d>1 whose prime factors avoid 1 mod5 and whose 5-adic multiplicity is at most one. This conclusion is uniform even for t=20,24,>=33 in official H2. If 5 divides phi(d), the bound still applies. The base factor itself also has a zero-charge internal true root: its product is 2 mod5, impossible if all roots are -1 mod5, and any uncharged true root has h=1, so is not a leaf.

There is an optional stronger congruence restriction on an arbitrary leaf true root: 2^t|5^w-1 implies 2^(t-2)|w by LTE v2(5^w-1)=2+v2(w). It is NOT required for the preceding universal internal-root argument.

## 4. Arbitrary t=1: mixed indices and almost all prime-power packets

Now x=-4 in 1+5 Z_5, k=1. Since d odd, Q_d=Phi_d(-4). Put C=Phi_d(1), equal to q for d=q^j, otherwise 1. Equation (1) implies

    Q_d/C = 1 - (5/2) phi(d) mod 5^(2+v5(phi(d))).          (3)

This is a rational congruence, where Q_d/C is a 5-adic unit. The direct 5 factor of Q_d has valuation v5(C) by (3); put R_d=Q_d/5^v5(C), the actual ordinary root product >1. True roots have h=1; the following existence proofs require no assumption about which source owns 3.

* If d has at least two distinct prime divisors, or d=5^j, then R_d=Q_d/C. Set m=1+v5(phi(d)). Equation (3) forces some w<=m by the same product-mod-5 argument as section 3. No such root can be a leaf by the same d/phi size contradiction. If the packet is 3-free then w is even, so the stronger bound 2 floor(m/2) applies.
* If d=q^j, q!=5 and q=+/-2 mod5, then R_d=Q_d=q mod5, neither +1 nor -1. Some true root must have w=0; it is internal.
* If d=q^j, q=1 mod5, k0=v5(q-1)>=1, then phi(d) has valuation k0. By (3) Q_d=q mod 5^(k0+1), so v5(Q_d-1)=k0. Some true root w<=k0. Again a leaf is impossible, since d>phi(d)>=2*5^k0 but d|(5^w-1) would give d<=(5^k0-1)/4.
* If d=q^j, q=-1 mod5, then phi(d)=-2*(-1)^(j-1) mod5. Equation (3) modulo25 gives (Q_d+1)/5 = (q+1)/5 - (-1)^(j-1) mod5. Unless q=4 mod25 with j odd, or q=19 mod25 with j even, this is nonzero. Thus v5(Q_d+1)=1. If all roots had w>=2, their product would be -1 mod25, a contradiction to this exact valuation. Some root w<=1, internal since a leaf with h=1 would be 1 or 9, neither prime. If 3-free, even w forces w=0.

Only the two indicated prime-power parity subclasses are not handled by this uniform w cap. In particular, put S={q|u:q=-1 mod5}. Among the tau(u)-1 nonbase packets, the theorem covers at least

    tau(u)-1 - sum_(q in S) ceil(v_q(u)/2).

Indeed each q can have at most one parity of j exceptional, and all mixed indices are covered. The exact exceptional count is smaller if q not 4 or 19 mod25. This counts distinct selected low-charge internal vertices, not independent statements about the same vertex.

## 5. Uniform proper-descendant cost and special subfamily absolute exclusion

In every covered packet let p be the selected root, w its own five charge and J its ordinary child product. Its exact row and order imply

    5^w J=(p+1)/2>=bd+1.

Write H_p,W_p for the dyadic and five charge sums in the forest of PROPER descendants, omitting the root. Its telescope gives J F_desc=2^H_p 5^W_p, where F_desc>1, so

    H_p+log_2(5) W_p > log_2(bd+1) - w.                   (4)

In t>=2 packets this is > t+log_2(2/5) (use d>phi(d)>=2*5^(m_d-1), w<=m_d). More precisely it exceeds t+log_2(phi(d)/5^M_d). In particular for v5(phi(d))=0 the root has w=0, and the cost is >log_2(bd+1). All selected proper descendant forests are disjoint across d, so these inequalities can be summed, with their left side bounded by (a-Y)+X log_2(5) (subtracting all selected root costs and the direct five charge is safe if wanted). In t>=2 this gives an all-index aggregate lower bound regardless of how many prime factors of u are large. It forces a growing descendant resource requirement, NOT a bound on a or the total available resource.

For t>=2 and u>1 no binary forest can have all its nonbase packet roots be leaves, even if the Fermat base forest is arbitrarily complex. This entire source geometry is excluded for all exponents. For t=1 the same exclusion holds if there is any covered d|u,d>1: in particular if u has at least two distinct prime factors (take a mixed d), or u=q^j,j>=2 (among the first two prime-power packets at least one is covered). A possible remaining unhandled geometry in t=1 has u a single prime q=4 mod25 whose single packet is all leaves; we do NOT assert existence. The characterization concerns only the nonbase roots; u=1 has no nonbase packet.

## 6. Odd a: complementary all-size charge/zero-charge-root count

If t=0, 3 is directly supplied. All nonbase ordinary roots and all their descendants are 1 mod3, and h+w is odd. A true root has ord_p(2)=2d. If p=3 mod4, then 2 is a quadratic nonresidue modulo p; the supplementary law for the Legendre symbol (2/p) gives p=3 mod8 and h=2. If p=1 mod4 then 2 is a quadratic residue (its order has strictly smaller dyadic valuation than p-1), giving p=1 mod8 and h=1. Thus a root 3 mod8 is necessarily positively charged with w odd.

For d>1, the Möbius product for Q_d modulo8 gives Q_d=3^mu(d) mod8, since only s=1 contributes a factor other than 1 modulo8. If d is squarefree, Q_d=3 mod8 forces an odd number of its true roots to be 3 mod8. Each contributes at least one five charge. For all nonbase squarefree divisors the selected roots are distinct, yielding

    X >= 2^omega(a)-1.

Also if d=q^j and q=3 mod4, Q_d=(2^(q^j)+1)/(2^(q^(j-1))+1) is 3 or 2 mod5 (j odd/even). Hence some true root w=0, since charged roots are -1 mod5. Its h must be 1 from the mod3 and mod8 rules, so it is a genuine internal vertex. For j=1 the squarefree packet requires both a charged root and an uncharged internal root; in particular at least two true roots. For j>=1 each of these prime-power packets requires a zero-charge internal true root, all distinct. These conditions cover arbitrarily large q and arbitrary multiplicities; they do not bound X.

## 7. Sources, verification, limitations

- Official H2 (still open, absolute bound on a, R1/R2 children open): https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Prior smooth-subfamily packet exclusion: https://github.com/miracleyacchi-lab/open-math-research/blob/9baf4bb83a103dc3b65c1d1ea04e7fb1f464c051/Erdos1052/Reports/source-packet-smooth-exclusion-20261215/PROOF.md
- Earlier report low-root-charge-packets-20261215 treated five-source packets using their first nonzero coefficient at 5. Here the binary packets are evaluated near +/-1 and use the exact arbitrary-index 5-adic valuation and normalized leading coefficient (1). The proof of the identities, the Euler-totient size contradiction excluding small-charge leaves, and their binary consequences are given above. No assertion of historical priority beyond comparison with these local reports.
- p-adic log/exp convergence conventions: Columbia University Class Field Theory notes, section 3.5.1, https://www.math.columbia.edu/~harris/website/content/2-courses1/1-mathematics-gr6657-spring-2026/cft-notes.pdf . All special coefficient and Jordan-divisibility estimates needed here are proved in section 2.

Verification: check.py (Python standard library only) ran twice with identical output. Exact checks include 12,000 Jordan sum/divisibility identities, 9,000 high-dyadic packet leading coefficients (including t=20,24,33,64 without expanding astronomical integers), 1,000 t=1 normalized unit valuations and prime-power classifications, 1,000 odd-a mod8 cases and 168 odd-a prime-power mod5 cases, plus 32 coefficients of each formal logarithm. These are regression checks, not a finite proof of the unbounded statements; the latter are proved in sections 1-6. No new actual unitary perfect number. No Lean kernel verification.

Remaining obstruction: even though every applicable packet must have a low-charge internal root, its proper descendant forest may grow without bound. Neither that mass nor X nor the critical counts are proved uniformly bounded. In particular a=2^t (u=1) still has no nonbase packets, and the large-index regime with allowed internal roots is not ruled out. No unrestricted absolute A on a is claimed.
