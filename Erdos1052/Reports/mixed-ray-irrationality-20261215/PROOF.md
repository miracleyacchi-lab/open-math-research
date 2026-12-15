# Irrationality of every infinite smooth-multiplier prime ray, and effective one-sided rational separation
2026-12-15 JST. Main all-size advance: removes the finite terminal-denominator/SCC assumptions entirely for a single infinite mixed ray. More generally works for any fixed finite multiplier-prime alphabet. A finite phase argument gives an explicit bound on valid rational shadow prefixes, even for rational denominators sharing multiplier primes. Consequence for odd-a H2: under unbounded X, every finite-leaf diagonal limit has at least TWO infinite rays, unconditionally in D. Not an absolute bound on X or a, not a Lean proof or official H2 closure.

## 1. General setup and irrationality theorem
Let S be any fixed finite nonempty set of primes. Let p_0,p_1,... be a strictly increasing infinite sequence of ordinary primes outside S, with
    p_j=m_j p_(j-1)-1,  m_j>=2 and S-smooth.
Write M_j=prod_(i=1..j)m_i, M_0=1, and
    theta_j=sum_(k>=1) 1/(m_(j+1)...m_(j+k)),
    alpha_j=p_j-theta_j.
Then 0<theta_j<=1 by geometric comparison with 2^(-k), alpha_j>0, and exactly
    theta_(j+1)=m_(j+1)theta_j-1, alpha_(j+1)=m_(j+1)alpha_j.
The abundance above the initial prime telescopes:
    prod_(j>=1)(1+1/p_j)=lim_j p_0 M_j/p_j=p_0/alpha_0.

THEOREM: theta_0 and alpha_0, and hence this abundance, are all irrational.

Proof. If alpha_0 were rational, let T be the subset of S with cumulative exponent tending to infinity in M_j. Since S finite and infinitely many m_j>=2, T is nonempty. Beyond a finite index, no prime of S\\T occurs in the multipliers. For each l in T, v_l(alpha_j)=v_l(alpha_0)+v_l(M_j) eventually becomes strictly positive. Choose a common index j0 after this has occurred for every l in T, and after all primes of S\\T have disappeared from multipliers. Write
    alpha_(j0)=A_0/D in lowest terms.
Then D>=1, gcd(D,prod T)=1, and A_0 is divisible by every prime in T. At all subsequent positions j the denominator of alpha_j stays exactly D and its numerator A_j is divisible by every prime in T. In particular
    r_j=D theta_j=D p_j-A_j
is an integer in [1,D], coprime to D and to every prime of T. The latter condition is the new ingredient: p_j is a prime outside S hence outside T, and D coprime to T.

Consider the finite directed graph of all such integers r, with edges
    r -> t=m r-D, m>=2 T-smooth, t a state.
For a target t, the multiplier of ANY incoming edge MUST be the full T-part of t+D:
    m=prod_(l in T) l^v_l(t+D).
Indeed t+D=m r and r coprime to T. It follows that the predecessor r=(t+D)/m is determined too. Thus every vertex has indegree at most ONE (counting labeled edges), for ALL denominators D, regardless of branching in the unfiltered graph. If D=1 the state 1 is allowed; the same argument applies.

Every directed cycle of an indegree-at-most-one graph has no entrance from outside and no competing cycle at its vertices, though there can be exits. A path leaving a directed cycle cannot enter ANY cycle thereafter. Hence an infinite path in a finite such graph must be periodic (in fact from its initial state): a repeated state must have been the starting state since two distinct incoming edges are impossible, and leaving that cycle would force termination. Its edge multipliers are periodic because each directed edge determines its multiplier.

Let q be the actual prime at the start of a repeated block. The block update is x -> Ux-V, where U is T-smooth and q does not divide U. Modulo q this affine permutation has order <=q: if U !=1 mod q, translate to its fixed point and the order divides q-1, while if U=1 mod q it is a translation of order 1 or q. After that many repetitions the actual prime is >q and divisible by q, impossible. Contradiction. No bound on multipliers, no recurrence assumption on the original word, no external deep theorem. This generalizes the earlier pure-dyadic irrationality and mixed finite-graph tests.

## 2. Finite rational-shadow paths for any denominator
The following quantitative strengthening does not require a rational ideal tail to agree exactly with an infinite path. Take a finite or infinite increasing prime ray as above, initial p=p_0, and an arbitrary rational ideal theta*_0=r/D in (0,1] in lowest terms, D>=1. Put alpha*_0=p-theta*_0>0 and let
    theta*_j=m_j theta*_(j-1)-1,
    alpha*_j=p_j-theta*_j=M_j alpha*_0.
A prefix j is valid if every theta*_i through j belongs to (0,1]. Let D_i be the reduced denominator of alpha*_i (same for theta*_i). It divides D. Every step between valid states satisfies
    m_i=(1+theta*_i)/theta*_(i-1)<=2D.
 
Call a valid step an EVENT if its multiplier contains any l in S with v_l(alpha*_(i-1))<=0. For each l the valuations v_l(alpha*_i) are nondecreasing and increase by a positive integer whenever the multiplier contains l. Therefore the number of such steps attributed to l is at most max(0,-v_l(alpha*_0))+1=v_l(D)+1 if the initial valuation is nonpositive (and 0 if already positive). A uniform upper bound on the number of event steps is
    E=|S|+sum_(l in S) v_l(D).
There are at most E+1 event-free segments. During an event-free segment all multipliers involve only the fixed set T of primes whose valuation is strictly positive at its start; this set does not change within the segment. If T is empty the segment is empty. Otherwise the reduced denominator D' remains constant, coprime to T, and D' alpha*_j is divisible by all l in T. The exact same filtered state graph as Section 1 applies on r_j=D' theta*_j, with at most D'<=D vertices and indegree <=1. This does NOT require D coprime to S, and does not assume the rational ideal is the true infinite tail.

A finite valid segment beginning at a prime q has at most D*q steps. Indeed if the state path has no repetition, its length is at most D-1. Otherwise it begins on a directed cycle of length l<=D, repeats it fewer than q times by the affine prime-return argument, and then can have at most l-1 further internal steps and at most D-l exit/acyclic steps. Thus <= (q-1)l+(l-1)+(D-l) <= D*q. There can be no transition into a second cycle. This proof counts all actual prime steps, including arbitrary choices to exit a cycle.

Set
    R_0=1,
    R_(i+1)=R_i (2D)^(D*p*R_i+1),  0<=i<=E.
Every valid prefix has cumulative M_j<=R_(E+1). Inductively at segment entry, current actual q<=p M_entry<=p R_i from affine growth. At most D*p*R_i subsequent event-free steps plus at most one event step multiply M by at most 2D each. The extra event in the final segment is an overestimate. Empty segments and stopping mid-segment cause no issue. This gives an explicit finite bound depending ONLY on S,D,p. In particular no infinite prime ray can stay in the rational ideal interval, giving an alternative proof of Section 1.

If D coprime to prod S and D alpha*_0 is divisible by every prime of S, there are NO events; the sharper single-segment bound is
    M_j <= (2D)^(D*p)
for every valid prefix. In the odd-a H2 finite-tail ideal studied in odd-mixed-escape, D is coprime to 10, alpha*_0=2^(H-1)5^W/D, and the prefix includes fixed roots 3 and 313 (with 313->157->79). Hence H>=8, W>=1, and saturation holds from the start. No graph acyclicity certificate, guarded SCC condition or finite denominator cutoff is required.

## 3. One-sided rational separation, arbitrary denominator
For a finite ray of length k use actual tails theta_j=sum_(i=j+1..k)1/(m_(j+1)...m_i), ending theta_k=0. For an infinite ray use the convergent actual tails from Section 1. Let an arbitrary positive rational ideal theta*_0 (reduced denominator D) satisfy delta=theta*_0-theta_0>0. Rebase as above, so
    theta*_j=theta_j+M_j delta
until any step under consideration; actual 0<=theta_j<=1. Denominators of ideal tails divide D.

If theta*_0>1, delta>=1/D immediately. Otherwise any ideal invalid state must be >1, never <=0. If all ideal states through the finite end are valid, M_k delta=theta*_k>=1/D. In the infinite case a first invalid step must occur by Section 2. If j+1 is the first invalid state, let eps=M_j delta and m=m_(j+1). Since theta*_(j+1)>=1+1/D and theta_(j+1)<=1, m eps>=1/D. At the last valid state,
    1/D <= theta*_j = theta_j+eps
         <= 2/m+eps <= (2D+1)eps.
Thus in every case
    delta >= 1/[D(2D+1) R_(E+1)]                       (A)
where R is from Section 2. For saturated input replace R_(E+1) by (2D)^(D*p). Valid for arbitrary D>=1, arbitrary finite or infinite actual prime rays and arbitrary finite S, no parity or fixed terminal-root assumptions. It is ONE-SIDED: if the ideal tail lies below the actual tail, it can hit zero at a finite step, and the above argument then gives no lower gap. No two-sided irrationality measure or transcendence claim is made.

## 4. Actual odd-a H2 consequence in the unbounded-X regime
Use previous global compactness (odd-mixed-escape): actual odd-a H2, X_j->infinity, hence a_j,e_j->infinity, admits a downward-closed limit forest with exact total ordinary abundance 2. The uniform tail bound holds irrespective of X. The fixed roots 3 and 313 (and fixed descendants) persist. The limit cannot be finite, since finite total ordinary abundance is smooth numerator divided by an ordinary root product containing 939, so cannot equal 2.

If there are finitely many leaves, there are finitely many branch vertices and components, hence after a finite prefix all remaining infinite components are disjoint unary rays. With m>=1 rays, starts p_i, prefix charges H,W, terminal root product D (3*313 divides D) and theta_i their mixed tails, the earlier exact product identity is
    prod_(i=1..m)(p_i-theta_i)=2^(H-1)5^W/D.
If m=1 this makes alpha_1 rational, contradicting Section 1 for S={2,5}. Therefore:
    Every finite-leaf limit of unbounded transfer has at least TWO infinite mixed prime rays.
There is now NO restriction on D, graph SCCs, finite leaf count (other than finiteness), initial label, multipliers, recurrence of multiplier words, or number of charged rows. This strictly replaces the former conditional single-ray exclusion D/939<=20000 or simple guarded SCCs. For individual source colors, if their limiting ordinary abundance is rational and that color has finitely many leaves and infinitely many vertices, it must also have at least two rays (divide out its complete finite prefix and finite branches). In particular if one color's limit is finite, the other color has rational abundance 2 divided by that finite rational product and must have at least two rays or infinitely many leaves. The all-infinite two-color case may have irrational limiting source abundances, and rational products of multiple irrational ray factors are not ruled out by the theorem.

For the same actual finite one-tail ideal from Section 2, combine (A) with delta<3p 2^(-Y) from odd-mixed-escape to obtain
    5^X < 6 D(2D+1)p (2D)^(D*p).
This holds for all D and p of that shape, with no graph assumption. HOWEVER it should not be treated as a numerically sharper bound on X: in that particular *actual finite* shape, the other source's entire ordinary root product divides D. If the continuing ray lies in the binary color, 5^e+1<=2D and e>=X. If in the five color, 2^a+1<=D (a odd) and 5^X<2^(Y+1)<=2^(a+1). Both give the much simpler 5^X<2D. The useful advance is the unbounded-D irrationality and shadow-prefix theorem, especially for limits where actual source roots can escape to infinity, NOT an improved numerical finite-shape transfer cap. This observation also clarifies the scope of the previous one-tail numerical bounds.

## 5. Remaining problem and sources
Multiple irrational infinite rays with rational product, and infinitely many leaves, are still unresolved. Neither the single-ray theorem nor the finite shadow bound implies that unbounded X families must have only one ray, or bounded D. Therefore no unrestricted absolute upper bound on X/a and no complete assigned H2 or Erdős 1052 solution. No Lean/kernel verification or comprehensive novelty-priority audit. All-size arguments are elementary proofs; finite arithmetic tests are controls only, not searches over actual UPN exponents.

Sources:
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Former global compactness, one-ray rational model, weighted graph and finite ideal delta: https://github.com/miracleyacchi-lab/open-math-research/blob/f48999bca470054f083d060cd5e1cb96ac56255c/Erdos1052/Reports/odd-mixed-escape-20261215/PROOF.md
- Former arbitrary-D conditional SCC test and recurrence: https://github.com/miracleyacchi-lab/open-math-research/blob/b43ce33a443d13497d73bfb329304816fea8663c/Erdos1052/Reports/odd-recurrence-scc-20261215/PROOF.md
- Former explicit finite affine prime-return bound: https://github.com/miracleyacchi-lab/open-math-research/blob/b082df5852ab1723a23418a4e73869e3ab529af1/Erdos1052/Reports/unrestricted-template-transfer-20261215/PROOF.md
- Former pure-ray irrationality: https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
