# Independent review: density of ordinary-supply failure

2026-12-07 JST. Reviewer: `/root`.

Reviewed manuscript: `continuation_closure_final_attack.md`, by `/root/source_obstruction`. The entire manuscript was read. Verdict: **PASS for its pointwise and relative-density statements. It gives neither a finite exceptional set nor H2 finiteness.** This is a paper-proof review, with no new Lean execution.

## 1. Pointwise lower bound

The canonical closure expands each distinct ordinary prime once, even after a collision, while the supply product retains every occurrence of each prime in all rows. If p divides the binary source, every ordinary q dividing p+1 is in that closure. Distinct q=2 modulo 3, outside 2 and 5, give distinct rows q+1, each supplying 3. They are ordinary primes at least 11, so none is the label 3 itself. The rows are also distinct from the two source factors.

Consequently, for odd a and every e>=1,

    B3(a,e) >= v3(2^a+1)+v3(5^e+1)
               + sum_(q counted by nu_minus(p)) v3(q+1)
             >= 1+nu_minus(p).

Every omitted factor has nonnegative valuation. A later source or descendant cannot remove this supply excess. The statement remains valid in a colliding canonical closure; it does not assume admissibility of the closure before using its valuations. In an actual unique-supply solution at odd a, ordinary 3 has required exponent one, so any counted q already obstructs completion.

The 3-free condition on the local core C is not a 3-free condition on the entire odd-a binary source. The manuscript makes this distinction explicitly. It also correctly notes that odd e would independently duplicate the source supply at 3.

## 2. Exact finite limiting distributions

For the baseline defined by a reduced class modulo M and complete splitting in the splitting field of x^3-2, fixing finitely many extra primes q not dividing M produces the compositum with Q(zeta_(M product q)). The intersection with the cubic splitting field remains Q(zeta_3). Every reduced class extending the original residue has the same singleton compatible Frobenius class and hence the same Chebotarev coefficient.

There are q-1 nonzero residues at each extra q, and exactly one makes p+1 divisible by q. Thus CRT gives an independent Bernoulli distribution with parameter 1/(q-1) for every fixed finite set. The finitely many p=q exceptions do not affect the limits.

This is an assertion about exact limiting prime proportions at a fixed modulus. The proof never uses a random-prime model as an assumption, nor any error term uniform in a growing modulus. For an independently checked source for the unconditional density input, see [Milne, Algebraic Number Theory, Theorem 8.31](https://www.jmilne.org/math/CourseNotes/ANT.pdf), together with the detailed input audit in `continuation_parent_review.md`.

## 3. Divergent mean and transfer to the squarefree subset

The cyclotomic special case gives pi(z;3,2) asymptotic to Li(z)/2. Partial summation gives a divergent reciprocal-prime sum, asymptotic to (log log z)/2. Removing finitely many primes dividing 10M does not change divergence, and replacing 1/q by 1/(q-1) changes the sum by a bounded amount.

For each fixed cutoff z, the Bernoulli sum has mean mu_z and variance at most mu_z. If mu_z>L, Chebyshev bounds its lower tail by mu_z/(mu_z-L)^2. First taking x to infinity at fixed z justifies this bound for limiting baseline proportions. The full count nu_minus is at least the truncated count.

If E is any baseline subset with lower relative density eta>0, its proportion of exceptions is bounded in limsup by eta^(-1) times the baseline upper bound. More explicitly, one first uses eta-epsilon as an eventual denominator lower bound and then lets epsilon tend to zero. Letting z tend to infinity proves the asserted zero relative density. This requires only positive lower density of E; it does not assume that the residue variables remain independent after squarefree restrictions. The earlier parent construction supplies eta>=2/3 for its particular E.

## 4. Uniformity in e and precise limits

For any fixed capacity K0, existence of even one e with B3(a(p),e)<=K0 implies nu_minus(p)<=K0-1 by the pointwise inequality. The same density-zero estimate therefore holds uniformly over arbitrary choices of e, and hence also over e satisfying the H2 filters. The e choice never enters the Chebotarev distribution.

A one-root complete closure with unique supply can have at most one counted q; otherwise two rows supply 3. If it is 3-free, it can have none. These necessary conditions justify the two stated corollaries even without adjoining an odd binary source.

All density statements count p, not distinct exponent values a(p). They allow infinitely many exceptional primes, allow a sparse subset on which the lower bound stays small forever, and do not control intersection with the separate square-scale/order exceptional set. In particular they cannot be promoted to a proof that every sufficiently large target exponent fails, a finite search bound, or a proof of H2. The manuscript retains these limits.

The density proof is a standard finite-sieve application of Chebotarev, CRT, and second moments to this specified family. Its usefulness here is its exact full-closure supply interpretation. This review does not make a worldwide novelty claim and does not reinterpret the finite 25-control experiment as proof of the density theorem.
