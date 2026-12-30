# Method limitation: exact uniform whole-class fractional schedules at ultraslow axes

Standalone elementary denominator bound. This is NOT an AOP counterexample or any rank defect. It explains why the current weighted full/medium/singleton common-bank approach cannot be assumed to extend to all arithmetic profiles merely by cleverer exact radix design.

Suppose a finite bank of N individual cells (positive integer total, e.g. N=Tκ type×pair×B cells) is partitioned into n classes of positive integer sizes, and every valid test selects some classes, total EXACT e cells, and at most m classes per test (physical plane-budget limitation). Suppose a probability distribution on valid tests gives every class the SAME inclusion marginal p=e/N (hence every cell same). Let incidence matrix A have class rows and test columns with 0/1 entries. If λ is the probability vector, normalize x=λ/p. Then A x=1, x≥0; every column has at most m ones, and multiplying equations by class sizes implies e Σ x=N. Thus every feasible fractional cover has Σ x=N/e, and
  n=1^T A x=Σ_j x_j |selected classes of j| ≤ m N/e.

Choose a basic feasible solution of A x=1,x≥0 (exists: eliminate linear-dependent positive-support columns successively, staying nonnegative and preserving sum; each step can reach a boundary since column nonnegative/nonzero). Its nonzero columns independent, say s≤n; select s rows giving nonsingular integer square submatrix M. Cramer's rule shows all nonzero x and their sum N/e have denominator dividing |det M|. Each column of M Euclidean norm≤√m. Hadamard gives |det M|≤m^(s/2)≤m^(n/2). Consequently
  e/gcd(e,N) ≤ m^(m N/(2e)).
Equivalently log reduced denominator ≤(m N/(2 e)) log m.

For the current collective type-bank arithmetic with N=Tκ, T=O(d), m=O(d), κ∼b, this necessary condition is
  log(e/gcd(e,Tκ)) = O(d² (b/e) log d).
If a proposed actual scale/arithmetic family has much larger reduced denominator, NO exact uniformly weighted complete-class schedule with this plane budget exists, regardless how class sizes or probability weights chosen. This is solely a limitation of the specific uniform-marginal/same complete-class selection proof method; it does not exclude nonuniform kernel-dimension arguments, different actual conormal tags/geometry, or true nondefectivity. No assertion here that every such arithmetic triple occurs at an actual critical rank; the implication is conditional on the literal integers of a tested format.