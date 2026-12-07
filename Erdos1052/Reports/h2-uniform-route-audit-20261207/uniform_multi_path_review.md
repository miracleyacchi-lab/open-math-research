# Independent review of the 220-path rational-limit construction

Reviewer task: bounded_leaves. Date: 2026-12-07 JST.

## Verdict

The mathematical construction in `uniform_multi_path_attempt.md` is valid, conditional only on the cited unconditional Haynes-White Theorem 1.6. It disproves the proposed uniform rational-gap extension for a fixed finite number of arbitrary-multiplier prime paths. It does not construct a complete 2,5-smooth prime forest or a solution of (E), and does not settle the original H2 or its bounded-leaf child.

The complete manuscript, not just its summary, was read. No substantive correction was required.

## External input checked

The locally retrieved primary Haynes-White author manuscript `uniform_haynes_white.txt` states at Theorem 1.6: for fixed kappa>20.1 there is epsilon>=0, and for all sufficiently large moduli n and every coprime residue, all x>n^kappa admit a prime in [x,x+x/n^(1+epsilon)). Section 3 treats exceptional and nonexceptional real-zero cases and explicitly avoids GRH. I independently inspected the exact theorem statement and the relevant proof paragraphs. Direct web retrieval of the Haynes-White PDF failed in my subtask, so I used the complete primary PDF/text already fetched by the parent; I do not claim an independent successful second download.

Primary links: https://arxiv.org/abs/1309.2562 ; https://citeseerx.ist.psu.edu/document?doi=0234b3dfbae9a02fcb28b14e2692a925a68a8862&repid=rep1&type=pdf .

I also independently opened and visually inspected Welch's primary thesis, printed page 102, Theorem 6.3.1. Its q^328 and x^(655/656) statement supports the earlier 6000-path version. That is not the input used in the final 220-path proof. Primary link: https://orca.cardiff.ac.uk/id/eprint/56147/3/U584908%20DEC%20PAGE%20REMOVED.pdf .

## Detailed checks

1. Set u=x^(1/22), n=q floor(u/q), q<=u/2. Then u-q<n<=u, hence u/2<=n<=u and n>=N0 at the chosen threshold. The reduced residue n-1 is admissible and q divides n. With y=x+1 and n<=x^(1/22), y>n^21 follows for x>=2. The upper interval endpoint satisfies p-x<1+2(x+1)/u<=4x/u because u+2<=2x. Thus every use of the inflated-modulus lemma is within Theorem 1.6's quantified range.

2. From x=F/(2-F), adjoining prime p>x gives F'<2 and exactly x'=x(p+1)/(p-x). If p-x<4x^(21/22), then x'>(1/4)x^(23/22). At x>=4^44 this is strictly greater than x^(45/44), and x^(45/44)>=4x. Also p<2x. There is no reversal of the approximation direction: every finite abundance stays below 2.

3. The seed A_*={3,7,11,13,17} has F=4608/2431 and x=2304/127>17. For real x, Bertrand applied to floor(x) yields an integer prime p>x and p<2x; no rounding hole occurs. The update gives x'>2x+1>p. Repetition therefore reaches the fixed threshold in finitely many steps and preserves freshness. A is fixed after this warm-up.

4. With alpha=45/44 and L=220, (1+1/44)^44>2 implies alpha^L>32. For n>=L let t=x_(n-L). The induction gives x_n>t^32 and p_(n-L)<2t. Hence q_n=3p_(n-L)<6t<0.5 t^(16/11)<0.5 x_n^(1/22), using t>=4^44. This verifies the required modulus bound for every later step, not merely finitely many initial steps.

5. At each step p_n>x_n and x_(n+1)>4x_n>p_n. The new prime exceeds all previous primes and the entire fixed prefix. The 220 residue-class subsequences are pairwise disjoint infinite ascending paths. The congruence modulo 3p_(n-L) makes every path multiplier divisible by 3; oddness makes it divisible by 2 as well.

6. The sequence x_n tends to infinity, and F_n=2x_n/(x_n+1) increases to 2. All logarithmic factors are positive, and the total product is finite, so grouping the product into 220 paths is legitimate. For n>=220 all path starts are fixed. Thus no positive gap to 2 can hold for all finite initial segments of this one fixed collection of paths.

7. Every added prime is 2 modulo 3, so every added row p+1 is divisible by 3. In exact (E), the ordinary prime 3 has right-side valuation at most one. Two added rows already violate unique ordinary supply. This is an explicit obstruction to interpreting the example as a complete forest, not merely an omitted unverified property. The path multipliers also fail 2,5-smoothness because of their factor 3.

## Consequence for the assigned child

The existing one-path gap remains valid. The failed step was extending it to arbitrary fixed path count without using the complete row factorization. Bounded leaves imply bounded branching; after a finite core every genuine complete ray has multiplier 2^h5^w. The construction violates that property at every extension. Therefore the remaining potentially valid route must exploit complete smooth rows, unique supply, and/or the full moving source equations. This review supplies no uniform K0(L0).

No numerical prime realization, finite exclusion sweep, local Lean run, or formal-kernel acceptance is claimed. General inequalities above were checked symbolically rather than replaced by numerical tests.

