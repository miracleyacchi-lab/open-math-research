# Fixed-e binary-source compression: an explicit small-coefficient bound by ruling out nonnegative recession directions

Date 2026-12-08 JST. Status M (paper proof) / C (arithmetic regression) / O (general fixed-e finiteness and H2 still open).

## Scope and prior work

Exact H2 declaration blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 read unchanged. Both e parities and all original filters retained. The new theorem holds more broadly for every positive exact E, without any H2 congruence exclusions. Start ledger b1700709a08c0234bfb2c43e3db85164c28eb9b5, 4963 lines; targeted comparison with the previous fixed-e general-proof audit, fixed-e structure, K20/K21 explicit bound, R2 bounded-exception bound, direct-source adjacent-cluster rank, recurrent-path/periodic compression, marked-star and sibling recovery. Full ledger retrieved, not an independent reproof of all archived results or a worldwide priority claim. No old repository access or official submission.

Classical sources rechecked: Subbarao-Warren (1966), DOI 10.4153/CMB-1966-018-4, fixed component count and fixed two-component finiteness; Graham (1989), Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27, 317-322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf, primary PDF text and page image (p318) checked. Neither establishes the present arbitrary fixed-e assertion. Erdős Problems #1052, Formal Conjectures and Open Proof Network list the global problem open. The new proof uses only elementary algebra, finite-dimensional linear algebra and prime factorization, no deep approximation theorem.

## 1. Setup

Assume positive a,e and exact E
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P is a finite set of distinct primes outside {2,5}. Ordinary supply is unique. The complete disjoint source forests D2,D5 are obtained by descending ordinary factors of each source and successor. Write h_p=v2(p+1), w_p=v5(p+1), c=v5(2^a+1), Y=sum_D5 h, X=e-sum_D5 w. At fixed e the five forest and X,Y are uniquely determined if its closure is admissible. Let H=sum_D2 h=a-Y, W=sum_D2 w=X-c. F(S)=prod_(p in S)(1+1/p). Then

F(D2)=T/(1+2^(-a)), T=5^X/2^Y.

D5 nonempty because 5^e+1>2 and v2=1; Y>=1. F(D2)>=1, so T>1 and X>=1, 1<=Y<3X, X<=e. If D2 empty, a=Y<3e, already bounded.

## 2. Compressed source and theorem

Mark all leaves, all vertices with >=2 children, and all unary vertices whose multiplier 2^h 5^w is not 2. Extra vertices may also be marked. Let m>=1 be the number of marks. Every unmarked vertex belongs to a unary chain with multiplier 2. Each marked vertex i has a (possibly empty) chain of length ell_i immediately above it, terminating just before the next mark or at the true root. Let p_i denote the marked prime and P_i its top-chain prime. The children in the compressed tree are the adjacent lower marks j. Then

p_i = 2^h_i 5^w_i prod_children P_j - 1,
P_i = 2^ell_i (p_i-1)+1.

This follows by induction from q_next=2q-1. There is one exponent variable h_i>=1 per mark and one ell_i>=1 variable per NONEMPTY chain. Freeze ell_i=0 for all empty chains; this point is essential for the final prime contradiction. Let z be the exponent vector and d its dimension, m<=d<=2m. a=Y+sum z_i. Keep all w_i and c fixed. Introduce variables U_i=2^h_i and V_i=2^ell_i (V_i=1 if empty). Form recursively the integer polynomials p_i,P_i with these variables, and R=prod_(compressed roots) P_i.

All are multiaffine (each variable appears at most to degree one because child variable sets are disjoint). The source equation is
G(U,V)=5^c R(U,V)-2^Y prod_all_variables U_i V_i -1=0 at the actual powers of 2.
Let J=2m+3X+3. Coefficient l1 norm of P_i is at most 4*5^w_i prod_children ||P_j||_1: p_i has norm <=5^w_i prod||P_j||+1; adding a run increases norm by at most 2. Thus
||G||_1 <=4^m5^X+2^Y+1 < 2^J.

**Theorem. For every actual E with nonempty D2,**
a <= Y + J d^(d/2+1) <= 3e + (2m+3e+3)(2m)^(m+1).
In particular, a bound on m gives an explicit finite a cap for fixed e, without a priori bounds on the lengths of the pure multiplier-2 chains, actual prime labels, vertex count, exponents, or shape. This is a different and much smaller bound in terms of the structural parameters than the prior iterated cutoff A(B); not a proof of the required uniform bound on m.

## 3. Exact dyadic clustering

Collect equal monomials in G. For each support vector v in {0,1}^d, its evaluated exponent is v.z. Sort by these exponents, split the list whenever consecutive exponent gap is >=J. Every resulting cluster sums to zero: at a split with high exponents >=s, the high sum is divisible by 2^s, and the absolute low sum is at most ||G||_1 * 2^(s-J)<2^s. Since total is zero, the low and high sums vanish. Apply this at all splits. Adjacent pairs inside each cluster give rows (v'-v).z=b with integer 0<=b<J. Let Az=b collect them; entries of A lie in {-1,0,1}. If t is a real vector with At=0, every monomial in a cluster gets the same factor 2^(v.t) on replacing z by z+t. Thus the polynomial identity remains valid at these real powers. This is a statement about the polynomial identity, not about primality at other evaluations.

## 4. Key new step: no nonnegative nonzero kernel direction

Suppose Au=0 for u>=0, u!=0. Evaluate the polynomial recursion at exponent vector z+s u for real s>=0. Original point s=0 is genuine. All U,V nondecreasing and >=1, and all p_i,P_i nondecreasing and >=3 by induction. Each p_i either stays constant or tends to infinity: it grows exactly when some h or run length on its descendant expression grows. Each P_i likewise grows exactly if p_i grows or its own run variable grows. These claims use positivity, not primality at deformed values.

The exact telescoping identity, valid for real positive polynomial evaluations, is
F_s = prod_i (1+1/p_i(s)) prod_i [V_i(s)p_i(s)/P_i(s)]
    = 2^(sum(z+s u)) 5^W / R(s)
    = 5^X/[2^Y(1+2^(-Y-sum(z+s u)))].
For an empty chain the corresponding run factor is 1. Hence F_s -> T as s->infty.

Let C be the downward-closed subset of the ORIGINAL genuine forest consisting of all fixed marked vertices and all original chains with both fixed bottom marked label and fixed length. If p_i is fixed but ell_i grows, include the marked vertex p_i but not the original chain above it. This is downward-closed: a constant marked label requires every descendant input to be constant. Let I consist of those fixed marked p_i whose own nonempty run length grows. Each member of I is a root of C. Let R_C be the set of roots of C and H_C,W_C its charge sums. Ordinary cancellation gives
F(C)=2^H_C 5^W_C / prod_(q in R_C) q, W_C<=W=X-c.
Growing marked label p_i -> infinity contributes 1 to the limit of both its marked factor and its run factor, since Vp/P=p/(p-1+1/V). Fixed label with fixed run contributes its original finite factors. A fixed p_i and growing V_i contribute additionally p_i/(p_i-1). Thus
T = F(C) prod_(p in I) p/(p-1)
  = 2^H_C 5^W_C / [prod_(q in R_C minus I) q * prod_(p in I)(p-1)].
If C is empty this says T=1, impossible. Comparing with 5^X/2^Y, no ordinary prime may occur in the denominator of this last expression because its numerator is 2,5-smooth. Therefore R_C=I, which is nonempty. Taking the 5-valuation gives X=W_C-sum_(p in I)v5(p-1)<=W_C<=X-c<=X. Hence c=0,W_C=X and every p-1 is a pure power of 2. Since p in I is an actual original prime, p=2^u+1. If u odd and >1 then p is divisible by 3 and composite, so either u=1 (p=3) or u is even. The ORIGINAL chain above p has positive length by the construction of variables. Its first parent 2p-1=2^(u+1)+1 equals 5 if u=1 (forbidden ordinary label), or is composite divisible by 3 if u even. Contradiction. This proof does not assume the deformed labels are prime; it only needs primality and the ordinary-label constraint at the original point and the original first unit step. Therefore ker A intersects the nonnegative orthant only at zero.

## 5. Explicit height bound

The polyhedron {x>=0 : Ax=b} is nonempty and compact. If it were unbounded, normalize an unbounded sequence by its sum of coordinates, take a convergent subsequence in the unit simplex, and obtain nonzero u>=0 with Au=0. At a point maximizing sum x_i choose one with minimal positive support. Columns corresponding to this support are independent: a nonzero dependency gives a small feasible perturbation in either sign; if its sum is nonzero one increases the objective, otherwise extend a direction until some positive entry reaches zero, contradicting minimal support. Select r<=d independent rows on the independent support. Cramer's rule, nonzero integral determinant with absolute value at least 1, and Hadamard give each positive coordinate <= J r^(r/2) (other columns have Euclidean norm <=sqrt(r), replaced column <=J sqrt(r)). Consequently sum z<=sum x<=d J d^(d/2). This proves the theorem.

## 6. Consequences and exact remaining obstacle

At fixed e, m must grow in every hypothetical a-divergent family, with a quantitative rate
liminf_(a->infty) m log(log a)/log a >= 1
using natural logs: from the theorem log a <= m log m + O_e(m+log(m+2)), and compare m with log a. If L is the number of binary leaves, B the number of binary branching vertices, and K the number of unary rows with multiplier !=2, then m=L+B+K<=2L+K (B<=L-#roots). Thus the divergence of actual leaves and non-unit pure rows has an explicit rate; bounded e bounds charged rows but not this pure complexity. The proof works for arbitrary varying supports and arbitrary topology, and no numerical cutoff on a or e. However it does not show that m is uniformly bounded at fixed e, and cannot be promoted to general fixed-e finiteness, the assigned H2 or the original conjecture. The missing step is now the count of marked pure rows and leaves, not the uncontrolled length of multiplier-2 runs. No completion percentage increase.

Negative control showing why genuine primes are indispensable: in the relaxed integer-labelled model take X=1,Y=2,c=0, marked leaf q=9 (h=1,w=1), one unit run length ell>=1. Its top label is 2^(ell+3)+1, so a=ell+3 and all algebraic source/abundance identities hold for every ell, but q=9 is composite and later labels can also be composite. This is not a unitary perfect family or a counterexample to the theorem.

## 7. Verification

Python 3 / SymPy 1.14.0 exact audit executed twice with identical output (local audit.py and verification.json). Three genuine E controls (60,87360,146361946186458562560000; all outside H2), 1 empty D2, 6 compressed shapes including extra markings, 27 compressed label checks, 6 exact bounded cluster polyhedra, 514 enumerated independent supports for the normalized kernel feasibility problem, 6 feasible basic points, 180 synthetic forests/704 marks, 180 synthetic exact cluster systems (artificial constant, not E), 186 zero clusters/7630 adjacent rows, 100 composite-start negative controls, 200 Fermat-form divisibility controls. Counts overlap. Same code replay, not an independent implementation. These checks do not substitute for the proof and give no H2 witness. Audit SHA256 ab13634207c04bd21db249ff17d71f806a52afbc3c788a62cea73081492212aa, Git blob 4caf6983b38b6aa1de8a1a471602ededa3b1473d; verification SHA256 08ae17661925c4ad5fa847b47529b9e7238106480e06ab45da19e8ea7b86c383, blob 23907ce11c0f5759430a984d6b6eec532ed9fa8d. Local Lean/Lake unavailable, no new kernel/axiom verification. No assignment/lease/automation or official checker/submission change.
