# A common unary word on an arbitrary branching skeleton

Fix a finite forest with roots assigned to the binary and five sources. A vertex with ordinary children of labels \(v_1,\ldots,v_j\) has the fixed rule
\[
                 v=2^h5^w\prod_i v_i-1,\qquad h\ge1,\ w\ge0.
\]
This includes terminals. Fixed positive integer tips representing an entire fixed subtree are equivalent, with its budgets included. Choose \(K>0\) distinct insertion positions on edges or above roots, allowing successive positions along a single path. At every position insert the **same unknown finite unary word** in the same direction. Its letters are arbitrary pairs \((h,w)\) with \(h\ge1,w\ge0\). The choices of source, fixed charges, fixed tips, positions and direct binary-to-five valuation are part of the template. Assume that each source has at least one insertion. We allow a word above a fork containing further word insertions below it. The number of letters, charges per letter and factor sizes have no a priori bound.

**Theorem.** Only finitely many words can realize exact H2 solutions on any such template. Indeed this holds just from the two exact source products, the two valuation budgets, and all realized ordinary labels being integers at least 3. No use is made of primality or a congruence sieve.

**Proof.** Put \(H=\sum h,\ W=\sum w,\ x=2^H,\ y=5^W,\ M=xy\). Composition from the bottom up gives the common map \(z\mapsto Mz-U\) with \(0\le U\le M-1\), by induction under \((M,U)\mapsto (mM,mU+1)\), \(m=2^h5^w\). The two budgets have the form \(a=a_0+KH,\ e=e_0+KW\) with constants \(a_0,e_0\). In particular a template fixes \(v_5(2^a+1)\) (including its appearance in \(e_0\)). In the ordinary H2 source equations, the distinguished factor in \(5^e+1\) is always 2. Divide neither side by an unknown factor.

Recursively evaluate each forest using two indeterminates \(M,u\), substituting \(z\mapsto Mz-u\) at each insertion. The two source products, including their fixed distinguished factors, are polynomials \(P(M,u),Q(M,u)\) in \(\mathbb Z[M,u]\). Both are nonconstant in \(u\) over \(\mathbb Q(M)\). In fact at \(M=1,\ u=-v,\ v\ge1\) each insertion adds \(v\); all fixed undecorated subtrees have positive labels in a realizable template. Each branch factor is positive and increasing in its child labels, so any source with an insertion grows without bound as \(v\to\infty\). An invalid fixed subtree with labels below 3 can instead be discarded at the outset. For this specialization an empty-child vertex of value 1 may be kept: it still has positive value, and positive children give a positive parent since \(2^h\ge2\).

Write \(A=2^{a_0},D=5^{e_0}\). The simultaneous equations for an actual word are
\[
             P(M,U)=1+A x^K,\qquad Q(M,U)=1+D y^K.
\]
Their resultant in \(u\), after substituting \(M=xy\), is a nonzero polynomial \(R(x,y)\). To prove nonvanishing, work over the rational function field \(L=\mathbb Q(M)(x)\), set \(y=M/x\), and suppose the two polynomials have a common root \(u\) in an algebraic closure of \(L\). Then \(u\) satisfies
\[
          (P(M,u)-1)(Q(M,u)-1)-AD M^K=0 .
\]
The polynomial on the left is nonconstant in \(u\) over \(\mathbb Q(M)\), since the degrees of the first two factors add. Thus \(u\) is algebraic over \(\mathbb Q(M)\). The first equation forces \(x\) to be algebraic over that field, contrary to its choice. The identification \(\mathbb Q(M,x)=\mathbb Q(x,y)\), \(M=xy\), proves the assertion, with no leading-degree specialization assumption. Necessity of \(R(x,y)=0\) for actual words follows from the Sylvester determinant, including at all specializations.

For completeness, a nonzero fixed polynomial cannot vanish at \(x=2^H,y=5^W\) on a sequence with \(H,W\to\infty\). Combine like monomials. At each zero choose a minimal zero subsum, and pass to a fixed subsum with at least two terms. Divide by one term. The resulting nondegenerate linear equation in a finite-rank multiplicative group has only finitely many ratio tuples by Evertse–Schlickewei–Schmidt, Theorem 1.1. On a subsequence the ratio of any two of its distinct monomials is fixed. Such a ratio has the form \(2^{iH}5^{jW}\), with integers \((i,j)\ne(0,0)\). Its 2-adic or 5-adic valuation contradicts divergence. [Evertse–Schlickewei–Schmidt, Annals of Mathematics (2002)](https://annals.math.princeton.edu/2002/155-3/p04)

Finally, if \(M\) is unbounded, take a subsequence on which \(M\to\infty\). At each insertion the output is at least \(M(z-1)+1\ge2M+1\). Each parent is at least its children in a realized tree. Each source contains an insertion and therefore its product grows to infinity. The source equations force both \(H,W\to\infty\). This contradicts the polynomial lemma. If \(M\) is bounded, \(H,W\) are bounded. Word length is at most \(H\), so the number of words is finite. This also gives finiteness for a finite union of templates.

**Relation to the previous research.** The [December 3 affine-ray separation theorem](../../Research/2026-12-03/affine-ray-separation/README.md) already handled fixed seed tops with one extension on each and matched multiplier products and small normalized affine differences. That work also proved the small-moving-coefficient lemma. Here fixed branching can be placed *between* different occurrences of the same unknown word, even in nested positions. Multiple occurrences on a branch may produce different powers of \(M\) on the two sources. Exact source products give an algebraic dependence argument even for these nonlinear root expressions. Conversely, independent unsynchronized paths growing on unboundedly many skeletons are still possible under the presently proved necessary conditions. This result gives no uniform \(A\) for H2.

The [integer controls](verify_support_cuts.py) include the Wall solution viewed as a template with two empty insertions and a nested-fork source resultant. The [affine path kernel checks](AffinePath.lean) cover word composition and its arithmetic bounds. The resultant and universal finiteness argument above are paper proofs.

[Effective bounds for a fixed scaffold](WORD_EFFECTIVE.md)・[non-negligible off-word cost on a moving scaffold](MOVING_WORD.md)・[multiple independent words with sparse tags](SPARSE_TAG_WORDS.md).
