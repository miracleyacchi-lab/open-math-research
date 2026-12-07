# Fixed-point polynomial arithmetic after the all-branches root disk

2026-12-07 JST. Starting repository snapshot: `348fdcd461456f04e40f2b330acefa65075764ce`. Earlier completed manuscripts are unchanged.

**Outcome.** There are two additional unconditional structural statements for genuine forests: the specialization in the five variable is primitive and irreducible whenever its total five-charge is positive; consequently the genuine two-variable tree polynomial, after removing its polynomial factors Z-1, is irreducible over Q. An exact parent-child resultant identity also retains genuine row information. However, the fixed-point norm bounds still retain degree and leading-coefficient costs and do not bound a or e.

A separate constructive lemma identifies a precise limitation of the summaries already obtained: any prime with the numerical size relation of a charged tree admits a polynomial with the same degree, leading five-power, constant term, prime evaluation, and an even smaller root disk. The construction preserves those numerical summaries but need not preserve the actual row recursion, direct charge at the root, or the new two-variable and edge-resultant structure. It is not a counterexample to H2 or a proof that no argument from full-source summaries can work.

## 1. Setting, notation, and comparison with previous work

Assume exact E,

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

with a,e>=1 and distinct ordinary primes outside {2,5}. Every ordinary prime has unique supply. Its complete row is

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in C(p)}q,
\qquad h_p\ge1,\quad w_p\ge0.
\]

For the finite downward subtree at p define

\[
P_p(Z,U)=Z^{h_p}U^{w_p}\prod_{q\in C(p)}P_q(Z,U)-1,
\quad D_p=\sum_{v\le p}h_v,\quad W_p=\sum_{v\le p}w_v.
\]

Thus deg_Z P_p=D_p, deg_U P_p=W_p, its highest-Z coefficient is U^(W_p), P_p(0,U)=-1, and P_p(2,5)=p. Set

\[
F_p(Z)=P_p(Z,5),\qquad H_p(U)=P_p(2,U).
\]

The inherited all-branches theorem places every root of F_p in |z|<rho<3/2, where rho^3-rho^2-1=0. With

\[
k_p=\operatorname{ord}_{Z=1}F_p,
\qquad G_p(Z)=F_p(Z)/(Z-1)^{k_p},
\]

G_p is primitive and irreducible, G_p(2)=p, and distinct vertices have relatively prime cores. Its leading coefficient is 5^(W_p) and its constant term is +1 or -1.

The following separate multiplicity is essential:

\[
\kappa_p=\max\{j:(Z-1)^j\mid P_p(Z,U)\text{ in }\mathbb Q[Z,U]\}.
\]

In general kappa_p can be strictly smaller than k_p. No identification of the two is made below.

The following existing manuscripts were read or directly compared: `root-disk-residual-20261205/PROOF.md`, `fractional-unit-disk-antichain-20261205/PROOF.md`, `aggregate-polynomial-root-mass-20261205/PROOF.md`, `cyclotomic-core-ceilings-20261206/PROOF.md`, the relevant passages of `analytic-component-limits-20261206/PROOF.md`, and `all-branches-prime-polynomials-20261207/PROOF.md` and `SOURCES.md`. In particular, the older fractional construction already provides unit-disk auxiliary polynomials and norms at moving scales. The statements below concern the actual fixed specializations and their factorization. This is a targeted comparison, not a worldwide priority claim or a new use of an external analytic theorem.

## 2. The actual five-variable specialization is irreducible

**Lemma 1.** For every genuine vertex and every complex u with |u|>=1,

\[
|H_p(u)|\ge1.
\tag{1}
\]

If W_p>0, then H_p has degree W_p, is primitive in Z[U], and is irreducible over Q.

**Proof.** The actual recursion is

\[
H_p(U)=2^{h_p}U^{w_p}\prod_qH_q(U)-1.
\]

The row coefficient 2^(h_p) is at least 2. At a leaf, and then inductively at an internal vertex, the reverse triangle inequality gives a modulus at least 2*1-1=1 whenever |U|>=1. Constant subtrees satisfy the same inequality. Hence all roots of a nonconstant H_p are strictly inside the unit disk.

Degree is W_p by induction: when positive degree is present, the highest-degree term has positive leading coefficient and cannot be cancelled by the final -1; a degree-zero subtree is the positive actual integer p. In particular, specializing Z=2 does not lower the U degree.

Every nonconstant integer factor A of H_p has all its roots beta inside the unit disk. Therefore

\[
|A(5)|=|\operatorname{LC}(A)|\prod_\beta|5-\beta|>4^{\deg A}>1.
\tag{2}
\]

Because H_p(5)=p is prime, two nonconstant integer factors are impossible. A nonunit integer content c is impossible as well: |c| would have to equal p, leaving a nonconstant primitive factor with value of absolute magnitude 1 at 5, contrary to (2). Gauss's lemma now proves the assertion. When W_p=0, H_p is the constant p and is not asserted to be primitive. □

## 3. Two-variable irreducibility after removing polynomial Z-1 factors

**Theorem 2.** For every genuine vertex,

\[
\boxed{R_p(Z,U)=P_p(Z,U)/(Z-1)^{\kappa_p}
\text{ is irreducible in }\mathbb Q[Z,U].}
\tag{3}
\]

The R_p belonging to distinct vertices are pairwise relatively prime. They remain normalized by R_p(0,U)=+1 or -1 and R_p(2,5)=p.

**Proof.** Suppose first that W_p>0. The integer polynomial P_p is primitive because its Z-constant term is -1. Factor it into irreducible integer polynomials. A positive-U-degree factor does not lose U degree upon Z=2 specialization: the product of all highest-U coefficients specializes to the nonzero highest-U coefficient of H_p. Lemma 1 therefore permits exactly one positive-U-degree factor, with multiplicity one.

All remaining nonconstant factors depend only on Z. Let A(Z) be their product. Since H_p is primitive and irreducible, A(2)=+1 or -1. Its roots are roots of F_p and lie in the inherited rho disk. Remove all its factors Z-1 and write A=(Z-1)^j B, with B(1) nonzero. If B were nonconstant, then for every root alpha of B,

\[
|2-\alpha|^2-|1-\alpha|^2=3-2\operatorname{Re}\alpha>0.
\]

It follows that |B(2)|>|B(1)|>=1, contradicting B(2)=A(2)=+1 or -1. Thus A is a unit times a power of Z-1. Removing the maximal such polynomial factor leaves the single irreducible positive-U-degree factor, proving (3).

If W_p=0, P_p is independent of U, and the inherited one-variable core theorem proves the claim directly. An irreducible polynomial over Q[Z] remains irreducible in Q[Z,U]. Finally, the R_p are primitive with constant Z-coefficient +1 or -1. If two shared an irreducible factor, their normalized irreducibility would make them associates. Evaluation at (2,5), where the removed factor equals 1, would force equality of the two prime labels. Thus distinct vertices give relatively prime cores. □

### 3.1 Why kappa and specialized k differ

There is a genuine local chain

\[
79\longrightarrow157\longrightarrow313\longrightarrow2503
\longrightarrow20023
\]

when read from leaf to parent. The complete rows are

\[
80=16\cdot5,\quad158=2\cdot79,\quad314=2\cdot157,
\quad2504=8\cdot313,\quad20024=8\cdot2503.
\]

Its root polynomial is

\[
P(Z,U)=UZ^{12}-Z^8-Z^7-Z^6-Z^3-1.
\]

Here P(1,U)=U-5, so kappa=0, whereas P(1,5)=0 and the Z derivative at (1,5) is 36, so specialized k=1. Moreover H(U)=4096U-457 is primitive and irreducible. The example uses true distinct prime labels and complete rows; it is only a local tree and is not asserted to complete either source or H2. The independent prime-rigidity investigation supplied and checked this control. It prevents an invalid substitution of k_p for kappa_p in (3).

## 4. Parent-child resultants retain information absent from the numerical summaries

Let q be an ordinary child of p. At every root alpha of G_q, the complete row polynomial gives F_p(alpha)=-1. The standard root-product definition of the resultant therefore gives

\[
\operatorname{Res}(G_q,F_p)
=(-1)^{\deg G_q}\,5^{W_qD_p}.
\]

Using F_p=(Z-1)^(k_p)G_p and multiplicativity of the resultant yields the exact absolute identity

\[
\boxed{|G_q(1)|^{k_p}
\,|\operatorname{Res}(G_q,G_p)|=5^{W_qD_p}.}
\tag{4}
\]

In particular, the core resultant along a true edge has no prime divisor other than 5. If W_q=0, it is a unit, and whenever k_p>0 one also has |G_q(1)|=1. If the parent has k_p=0, its edge resultant has absolute value exactly 5^(W_q D_p).

The two-variable cores give an equally direct identity over Q(U). Their highest-Z coefficients are U^(W_q). At a zero of R_q the parent P_p is still -1. If kappa_p>0, evaluating the parent recursion at Z=1 shows

\[
U^{w_p}\prod_{q\in C(p)}P_q(1,U)=1.
\]

Thus w_p=0 and each P_q(1,U) is +1 or -1; in particular kappa_q=0 for every child and R_q(1,U)=+1 or -1. If kappa_p=0 there is no Z-1 factor to remove. In either case,

\[
\boxed{\operatorname{Res}_Z(R_q,R_p)
=\pm U^{W_qD_p}.}
\tag{5}
\]

This is genuine polynomial row information. Its exponent contains the unrestricted degree D_p. No bound on that degree follows merely by observing that the resultant is supported at one prime after U=5 specialization.

## 5. What the fixed-source norm actually yields

Consider a binary-source root p dividing 2^a+1. Apart from p=3, G_p has no common factor with Z^a+1. One can see the required cases directly. If W_p>0, G_p is primitive irreducible with leading coefficient 5^(W_p)>1 and cannot be a cyclotomic factor of a monic integer polynomial. If W_p=0 and the tree is internal, a positive real root greater than 1 propagates from a leaf through the pure recursion, survives removal of Z-1, and excludes cyclotomicity. A pure leaf has p=2^h-1 with h prime; the order of 2 modulo p is h, so source divisibility forces h=2 and p=3. This agrees with the independent prime-rigidity classification. The exceptional p=3 gives G_p=Z+1 and a zero resultant when a is odd.

For every other binary-source root, reduction modulo p has the common root 2, so

\[
0\ne N_p=\operatorname{Res}(G_p,Z^a+1),\qquad p\mid N_p.
\]

Writing d_p=deg G_p and defining the Mahler measure directly by

\[
M(G_p)=5^{W_p}\prod_{\alpha}\max(1,|\alpha|),
\]

the elementary product estimate is

\[
\boxed{\begin{gathered}
p\le|N_p|,\\
|N_p|\le 2^{d_p}M(G_p)^a,\qquad
|N_p|<5^{aW_p}(1+\rho^a)^{d_p}.
\end{gathered}}
\tag{6}
\]

These are two separate upper bounds; no ordering between their right-hand sides is asserted. Taking logarithms leaves respectively

\[
\log p\le d_p\log2+a\log M(G_p),
\qquad
\log p<aW_p\log5+d_p\log(1+\rho^a).
\tag{7}
\]

Neither is an upper bound for d_p, W_p, or a. It is not legitimate to replace their moving degree or Mahler measure by a fixed constant.

In the five-source direction, for a root with W_p>0, Lemma 1 makes Res(H_p,U^e+1) a nonzero integer divisible by p. If L_p is the positive leading coefficient of H_p, its unit disk gives

\[
p\le|\operatorname{Res}(H_p,U^e+1)|<2^{W_p}L_p^e.
\tag{8}
\]

Here L_p is not in general a pure power of 2: complete pure subtrees become positive integer constants when Z=2. If B is the ancestor closure of the positive-charge vertices, then

\[
L_p=2^{\sum_{v\in B}h_v}\prod_{T\text{ outside }B}p_T
\le2^{D_p}.
\]

Thus (8) still costs at most e D_p log2 plus W_p log2; it does not eliminate the degree cost. If W_p=0, H_p is constant and this irreducible-polynomial argument is not being applied.

The earlier `root-disk-residual-20261205` already uses changes of scale to trade these costs against residual charges. The fixed-point factorization theorems remove uncertainty about irreducible cores but do not provide a new uniform bound on the residual, degree, or charge. No fixed-degree or fixed-field theorem is invoked with its hypotheses silently allowed to move.

## 6. Exact realization of a charged tree's numerical summaries

**Theorem 3.** Let C=5^W>=5, D>=2, and let p be an odd prime satisfying

\[
C2^{D-1}<p<C2^D.
\tag{9}
\]

There is an explicit integer polynomial Q with degree D, leading coefficient C, constant term -1, Q(2)=p, and all complex roots strictly inside |z|<7/5<rho. After removing every factor Z-1, its quotient is primitive and irreducible. Quotients constructed for distinct p are pairwise relatively prime.

**Construction.** Let

\[
S=C2^D-p=c2^{D-1}+R,
\qquad0\le R<2^{D-1}.
\]

Then 0<=c<=C-1. Since S is odd and D>=2, R is odd and nonzero. Write its binary polynomial as

\[
B_R(Z)=\sum_{j=0}^{D-2}b_jZ^j,
\quad b_j\in\{0,1\},\quad b_0=1,\quad B_R(2)=R.
\]

Set

\[
\boxed{Q(Z)=CZ^D-cZ^{D-1}-B_R(Z).}\tag{10}
\]

The degree, leading coefficient, constant term, and evaluation follow immediately. For r=|z|>=7/5, the reverse triangle inequality gives

\[
\begin{aligned}
|Q(z)|
&\ge Cr^D-cr^{D-1}-\sum_{j=0}^{D-2}r^j\\
&\ge r^{D-1}\left(C(r-1)+1-\frac1{r-1}\right)
 +\frac1{r-1}>0.
\end{aligned}
\]

The bracket is increasing in r>1 and is at least 5*(2/5)+1-5/2=1/2 at r=7/5. This proves the strict disk. Also (7/5)^2(7/5-1)=98/125<1, so 7/5<rho.

The prime-core irreducibility proof applies verbatim: the quotient after removing all Z-1 factors has integer coefficients, constant term +1 or -1, nonzero value at 1, and prime value p at 2. Any two nonconstant integer factors would each have absolute value greater than 1 at 2. Distinct prime values give relatively prime normalized cores.

Only k=0 or k=1 can occur for Q. If Q(1)=0, then c+sum b_j=C and

\[
Q'(1)=c+\sum_j(D-j)b_j>0,
\]

so its root at 1 is simple. This observation ensures that the degrees of the irreducible quotients grow whenever D grows. □

### 6.1 What is and is not preserved

Every genuine nonempty tree satisfies the exact telescoping identity

\[
p\prod_{v\le p}(1+1/p_v)=2^{D_p}5^{W_p}.
\]

In exact E, the ordinary abundance product is less than 2, so every complete tree has abundance strictly between 1 and 2. Therefore each charged tree with D_p>=2 satisfies (9). Its root polynomial can be replaced by (10) while preserving p, D_p, W_p, its leading coefficient, constant term, and all the root-disk and prime-core conclusions. If D_p=1, the tree consists of one leaf and p=2*5^(W_p)-1; the unchanged polynomial 5^(W_p)Z-1 handles this case. Pure root trees can simply be retained.

Doing this for the roots of an existing complete source preserves every source evaluation and all total numerical degree and five-charge budgets. It does not preserve the actual recursive polynomial identities connecting the vertices. The same individual construction at nested vertices would still not enforce the edge identities (4) or (5).

It also need not preserve the stronger signature of direct charge at the root. In the known exact-E control with (a,e)=(18,4), the true root 109 has row 109+1=2*5*11, with 11+1=4*3 and 3+1=4. Its actual polynomial is

\[
F_{109}=5Z^5-5Z^3-5Z-1,
\qquad F_{109}(1)=-6.
\]

Construction (10), with the same p=109,D=5,W=1, instead gives

\[
Q_{109}=5Z^5-3Z^4-Z-1,
\qquad Q_{109}(1)=0.
\]

The true root is directly charged, so its polynomial is irreducible and its value at 1 is -1 modulo 5. The artificial replacement has a factor Z-1 and fails that signature. This is a concrete failure of row preservation inside a genuine completed source, not a new exact-E solution or an H2 counterexample.

For a single root, the summaries in Theorem 3 permit unbounded degree even at fixed C=5: every prime p>10 has D=ceil(log2(p/5)) satisfying (9), and D tends to infinity as p does. Even single-source divisibility can be retained along an unbounded sequence. Choose a prime divisor p_j of 2^(2^j)+1. These Fermat numbers are pairwise relatively prime, hence the chosen primes are distinct and unbounded; each satisfies ord_(p_j)(2)=2^(j+1). Applying (10) for the sufficiently large p_j retains p_j | 2^(a_j)+1 with a_j=2^j. This does not complete the source, impose all original exponent filters, or produce a genuine ordinary forest.

The valid conclusion is limited: individual root summaries admit unbounded degree, and even replacing roots inside an actual full source need not retain their true polynomial recursion. No unbounded family satisfying all full-source numerical summaries has been constructed here. Thus this is not a general impossibility theorem for proofs from full-source data.

## 7. Derivative audit of the artificial realization

For (10), put M=C2^D and s=M-p=S. Direct differentiation gives

\[
\varepsilon_Q:=\frac{2Q'(2)}p-D
=\frac{c2^{D-1}+\sum_{j=0}^{D-2}(D-j)b_j2^j}{p}>0.
\tag{11}
\]

The geometric sum

\[
\sum_{j=0}^{D-2}(D-j)2^j=3\cdot2^{D-1}-D-2
\]

and p>C2^(D-1) yield the uniform single-root bound

\[
\boxed{0<\varepsilon_Q<1+2/C\le7/5.}\tag{12}
\]

This does not imply a uniform bound on the sum over an unbounded number of roots. An estimate in terms of s alone retains a logarithmic cost. If N is the numerator in (11), then

\[
N=s+\sum_{t=2}^D\sum_{j\le D-t}b_j2^j
\le s+\sum_{u=1}^{D-1}\min(s,2^{D-u}).
\]

Splitting this geometric sum where 2^(D-u) first falls below s gives the safe bound

\[
\boxed{\varepsilon_Q\le\frac{s}{p}
\left(\log_2\frac{M}{s}+3\right).}\tag{13}
\]

For clarity, when s>=2^(D-1), the geometric tail is less than 2^D<=2s, so N<3s and (13) follows because M/s>2. When s<2^(D-1), use k=ceil(log2(2^D/s)); at most k-1 tail terms are bounded by s, while the remaining geometric tail is at most 2s. This gives N<=(k+2)s<=(log2(2^D/s)+3)s and hence (13).

The binary pattern s=2^(D-k)+1 produces a weighted contribution k*2^(D-k)+D. Therefore a bound of the form N<=K*s+O(D) with fixed K does not follow from binary algebra alone: taking k large and then D much larger makes that inequality false for odd integer evaluations. No claim is made that this particular sparse pattern gives infinitely many primes. The aggregate condition sum(s/p)<1 alone does not uniformly bound an entropy sum of the shape sum(delta log(1/delta)). Consequently the independently obtained derivative bound for genuine forests is additional recursive information, and it is not asserted to be automatic for all artificial replacements.

## 8. Why a root disk or a unit resultant is not a degree bound

No Kronecker or Schur classification is needed for this basic check. For distinct primes ell and m, the elementary cyclotomic polynomials

\[
\Phi_\ell(Z)=1+Z+\cdots+Z^{\ell-1}
\]

are irreducible: after Z is replaced by Z+1, Eisenstein at ell applies. They have constant term 1, leading coefficient 1, all roots on the unit circle, and unbounded degrees. Moreover Res(Phi_ell,Phi_m)=1: on the nontrivial ell-th roots of unity, the values (zeta^m-1)/(zeta-1) have product 1 because exponentiation by m permutes those roots. Thus even all pairwise unit resultants and a unit-circle root bound do not bound degree. This family is not claimed to have prime values at 2 or to satisfy a binary source; the stronger prime-value control is supplied separately by Theorem 3.

The genuine two-variable irreducibility and edge-monomial identities established here remain stronger than that artificial summary. What is still missing is an inequality using these row-compatible polynomials and both literal sources that controls D_p, W_p, k_p, the number of roots, or the total degree independently of a,e. Equations (7), (8), and (13) display the surviving costs rather than assuming them bounded. No original source exponent or degree has been capped, and H2 remains unresolved by this investigation.
