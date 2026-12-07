# Additive budget barrier for cyclotomic active-factor inequalities

Independent mathematical review, 2026-12-08 JST. This note proves a limitation of a proposed aggregation step; it is not an H2 solution or a counterexample to H2. The input theorem is `cyclotomic-active-rank-20261208/PROOF.md`, immutable commit `30845a8933dce8f0512246d144537e1009dcb519`, blob `a3e05d7b9ba935385893c8d0f0ce41b15d9dfbe7`.

## 1. Exact degree budget

Fix a source base beta in {2,5}, source exponent N=b*u with b a power of 2 and u odd. The complete source splits into packets indexed by d|u:

    Q_d = Phi_(2*b*d)(beta),  n_d=b*d,  R_d=rad(d),  m_d=n_d/R_d.

Their polynomial degrees are

    deg Q_d = phi(2*b*d) = b*phi(d)
            = n_d * product_(q|R_d)(1-1/q).

Consequently

    sum_(d|u) deg Q_d = b*sum_(d|u)phi(d)=N.

This is a polynomial degree identity. It does not assert log_beta(Q_d) equals its degree; the latter has a bounded correction. Ordinary supply uniqueness makes the actual packet forests pairwise disjoint, so their actual row and cross charges are additive as well.

## 2. Coefficient ceiling for every active subset

For a packet with radical R, choose ANY subset A of the positive divisors of R containing1, and r>=0 independent marked rows. The active binomial exponents are n/t for t in A; containing1 means the primitive index n itself is active. Put k=|A|>=1, D=r+k, C(t)=t^(t/2), and

    f=F/n = sum_(t|R,t not in A) 1/t,
    alpha = 1/C(D)-f.

The earlier rank theorem has residual lower bound J0>=n*alpha. Replacing C(D) by its ceiling only weakens this lower bound, so the following applies to either convention:

    alpha <= [phi(R)/R] / C(r+1).                 (A)

Proof. Let U be the set of prime divisors q of R whose singleton divisor q belongs to A. Because1 is also active, j=|U|<=k-1. Define

    y=product_(q in U)(1-1/q),
    z=product_(q|R,q not in U)(1-1/q),
    sigma=sum_(q|R,q not in U)1/q.

Every missing prime divisor q is itself a distinct frozen divisor in the cost f, so f>=sigma. All primes are odd, so y>=(2/3)^j>=2^(-(k-1)). Also C(i+1)/C(i)>=2 for integral i>=1: its square is (i+1)*(1+1/i)^i >=2(i+1)>=4. Therefore

    C(r+k)/C(r+1)>=2^(k-1),
    1/C(r+k)<=y/C(r+1).

The elementary product inequality `1-product(1-x_i)<=sum x_i` for x_i in[0,1] gives sigma>=1-z. Since y/C(r+1)<=1, we obtain

    alpha =1/C(r+k)-f
          <=y/C(r+1)-sigma
          <=y/C(r+1)-(y/C(r+1))(1-z)
          =yz/C(r+1),

which is (A). The right side is positive, so (A) also bounds max(alpha,0).

This proof allows arbitrarily many exponent primes, arbitrarily large exponents, and arbitrary active subsets, including sets not closed under taking divisors. No bound on X or on the number of vertices is used. The earlier divisor-core choices are the special case A={t:t|R0}, where k=2^omega(R0) and the frozen cost equals the difference of the two positive Euler products. If1 is not active, f>=1 and the formula alpha is nonpositive whenever D>=1; no positive primitive-index lower bound is obtained that way.

For any fixed cardinality k, the optimal active set for this scalar coefficient consists of the k smallest positive divisors of R: it maximizes the removed reciprocal sum and hence minimizes f. Thus optimizing over all subsets requires examining only these prefix sets. This is an exact finite optimization identity, not an arithmetic restriction on actual packets.

## 3. Consequence for aggregation

If every packet uses the same number r of independent marks, (A) and the exact degree identity give

    sum_(d|u) n_d*alpha_d <= N/C(r+1).

If each packet uses an arbitrary r_d>=1, the universal consequence is

    sum_(d|u) n_d*alpha_d <= N/2.               (B)

More generally if r_d>=r_min>=0 for all selected packets, their positive contributions sum to at most N/C(r_min+1), by monotonicity of C. This includes r_min=0 without a missing zero-dimensional case: every adaptive source selection includes the top source exponent, so D>=1.

Omitting packets preserves the upper bound N/2 because it is valid term by term against their nonnegative degrees. One should omit negative-alpha inequalities, which are uninformative; their positive parts also satisfy (A).

The earlier binary lower bound subtracts the extra nonnegative factor-count and ceiling costs, so it has an even smaller right side. Consequently the scalar procedure of summing these active-factor inequalities and comparing with the total available weighted source budget cannot force an overspend. This conclusion now covers arbitrary active subsets of the primitive binomial factors, not only the earlier divisor-core activations. Its positive index contribution is at most half the source degree whenever at least one row is marked per packet.

This is deliberately a restricted conclusion. These inequalities still constrain concentration: marking a large actual row can substantially reduce the left side. The statement does not exclude a successful proof that combines them with an independent theorem forcing enough mass into a controlled number of marked rows, nor does it say every abstract budget profile is realized by a prime forest.

For the actual full source S, the total weighted budget is exactly

    T=H+W*log_beta(gamma)
     =log_beta(beta^N+1)+log_beta(F(S)) > N.

Thus (B) lies below the available total budget. Without a separate lower bound on the amount removed by the marks, it cannot contradict the total budget. With no marks (r=0), the aggregate index contribution is at most N, while the actual unmarked weighted budget already exceeds N, making the aggregate scalar comparison automatic. Vertex-count terms only increase the cost side.

In the full two-source balance, converting both source budgets to natural logarithms yields exactly

    T_2*ln2 + T_5*ln5 = a*ln2 + e*ln5 + ln2.

Using both sources together does not remove the same factor-of-two slack in the marked scalar aggregation.

The coefficient ceiling is sharp as a statement about this scalar method. For R=1,A={1},r=1, alpha=1/2 and phi(R)/R=1. If one excludes this base packet, take R=q an arbitrarily large odd prime, A={1},r=1. Then alpha=1/2-1/q and

    alpha / (phi(q)/q) = (q-2)/(2(q-1)) -> 1/2.

These are algebraic coefficient examples, not assertions that arbitrary such packets extend to actual prime forests or H2 solutions.

A better forest norm, including one whose excess depends only on the number of marked vertices, does not alter the proof of (A): alpha is determined by the active dimension and the frozen source exponent cost alone. Such a norm can strengthen the resulting concentration theorem by removing the old duplicated H0 or vertex-count cost. Nevertheless, plain summation still has the coefficient ceiling (B); a theorem controlling how actual mass is distributed is needed to exploit it.

## 4. Common-scale sum has the same degree obstruction

The common scales satisfy the exact multiplicative identity

    sum_(d|u) m_d
       =b*product_(q^k || u) [1+(q^k-1)/(q-1)].

For d>1, phi(rad(d))>=2, so

    m_d = b*phi(d)/phi(rad(d)) <= b*phi(d)/2.

Therefore

    sum_(d|u,d>1) m_d <= (N-b)/2,
    sum_(d|u) m_d <= (N+b)/2.                 (C)

In particular, eliminating the artificial factor-count/vertex-count costs from a local common-scale theorem will not by itself make the unweighted sum of the common scales exceed the source budget. Multiplying the local inequality by phi(rad(d)) would restore the polynomial degree, but it would also multiply its row charges by this unbounded factor; disjointness does not justify discarding those weights.

## 5. Rediscovery control

An exploratory one-row affine calculation reproduced the existing full-source half-row bound. The parent checked the ledger and identified the explicit prior attribution at ledger line 3676; it is not new progress. This note retains only the aggregation ceiling and exact common-scale sum as the useful output.

No formal Lean verification, H2 witness, absolute exponent bound, or claim that all earlier proof files were independently reproved.
