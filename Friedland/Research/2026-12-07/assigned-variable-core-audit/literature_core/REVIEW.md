# Literature and shared-core review — 2026-12-07

Scope: targeted primary-source review for the assigned square Friedland parent. This is not an archive-wide or literature-wide exhaustive audit. No Lean execution or remote modification by this reviewer.

## 1. The near-cube family is a previously known theorem

Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5 (21 January 2011), section 5, equation (5.6), explicitly records that `(n-1,n,n)` is perfect when `n=0 (mod 3)`. The same paragraph attributes (5.3)–(5.6) to V. Strassen, *Rank and optimal computation of generic tensors*, Linear Algebra Appl. 52/53 (1983), 645–685, DOI 10.1016/0024-3795(83)80041-X.

Primary sources:

- https://arxiv.org/pdf/0805.3777 — printed page 12, equations (5.5)–(5.9); bibliography [28] on printed page 23.
- https://www.sciencedirect.com/science/article/pii/002437958380041X — publication metadata and abstract accessible; full original Strassen PDF was not accessible through the available web reader.
- T. Lickteig, *Typical tensorial rank*, Linear Algebra Appl. 69 (1985), 95–120, https://people.tamu.edu/~jml/lickteig.pdf. Printed page 97 explicitly states its cubic-shape results are based on Strassen's quasicubic `(n,n,n+2)` and `(n,n,n-1)` results.

Putting `n=6t+3` gives exactly

`grank_C(6t+2,6t+3,6t+3)=(6t+3)^2/3=3(2t+1)^2`.

Therefore the prior report's qualification "possible overlap" can be made precise: the entire rank formula was already known, including all finite exceptions. A correct independent explicit witness or original-definition formalization would still have value, but the rank formula itself is not new mathematical coverage relative to the literature.

The recorded classical theorem is stronger in parity: for every integer `q>=1`,

`grank_C(3q-1,3q,3q)=3q^2`.

For the assigned parent only the cases satisfying its original hypotheses should be used; in particular, the odd first-axis subfamily `(6t-1,6t,6t)` is also classically covered. This is literature coverage, not a new result or Lean certificate.

## 2. Other exact classical masks that should precede any scan novelty counts

Friedland section 5, equations (5.3), (5.7), (5.8), records the even-width three-slice cases, every four-slice square, and every cubic `(n,n,n)` with `n!=3`. Lickteig's primary paper proves the cubic formula. Any coverage scan should separate these known cases before reporting new results relative to the literature.

Lickteig Corollary 3.4 (printed page 107) gives perfectness for ordered dimensions `(n,m,l)` with `m,l` even and `nm/(n+m+l-2)` integral. For square `(a,m,m)`, this is the sufficient arithmetic mask

`m even` and `(a*m) % (a+2*m-2) == 0`.

It is only sufficient; its failure establishes nothing about defectivity.

No source found here resolves every remaining arbitrary square format. AOP, *Induction for secant varieties of Segre varieties*, https://arxiv.org/pdf/math/0607191, gives exact partial-secant induction (Theorems 3.4 and 3.5 in the arXiv version). In three vector-space dimensions `(a,b,c)`, the superabundant splitting implication is:

- split `a=a'+a''`, `r=r'+r''`, `u_B=u'_B+u''_B`, `u_C=u'_C+u''_C`;
- prove partial tangent surjectivity for `(a',b,c;r';u_A+r'',u'_B,u'_C)` and for `(a'',b,c;r'';u_A+r',u''_B,u''_C)`;
- then the parent partial tangent system is surjective.

The added first-axis arms are indispensable. Ordinary generic-rank results for both pieces alone do not discharge these hypotheses. This is exactly the correlated partial-arm issue, not an automatic solution of the remaining parent.

The BFZ review, arXiv:1912.06854v4, https://arxiv.org/html/1912.06854v4, section 4.4 (Conjecture 4.12), continues to state the general formula as a conjecture and lists the established small-axis and cubic families. Current FormalConjectures documentation likewise labels the exact original formula as open. A targeted search is not a guarantee that every later publication has been checked.

## 3. Rigorous coordinate-core identity; limitation of proposed sharing

This section is a linear-algebra observation about a precisely specified coordinate model, not a theorem asserting that the actual remaining pure constraints realize that model.

Let `h>=1`, let diagonal mixed marks be `(l,l)` for `0<=l<k<=h`, and remove these marked diagonal cells. For pair `i`, let `F_i0,F_i1` be matrices supported on prescribed coordinate sets `S_i0,S_i1` among the remaining cells. At label `l`, the mixed core equations are, for each cell incident to `(l,l)`,

`sum_i alpha_il (F_i0[u,v]+lambda_il F_i1[u,v]) = 0`.

A row exists for `(u,v)` at label `u` if `u<k`, and at label `v` if `v<k`; these are different labels except at removed diagonal marks. Thus the matrix is block diagonal by cell.

Define `c_uv = 1_{u<k}+1_{v<k}` and `n_uv = # {(i,j): (u,v) in S_ij}`. Over characteristic zero with generic independent nonzero `alpha_il` and generic `lambda_il`, the exact rank is

`sum_(u,v) min(c_uv,n_uv)`.

Proof: each cell has 0, 1, or 2 rows. A nonzero one-column minor is immediate. For two variables from the same pair, its determinant at different labels `u,v` is a nonzero multiple of `lambda_iv-lambda_iu`. For variables from distinct pairs, the two-by-two determinant is a nonzero polynomial in the independent pair-label amplitudes (and slopes). All the finitely many required nonzero minors coexist on an irreducible affine parameter space. This argument concerns only the actual coordinate-core matrix just defined.

In this model a mixed label can indeed serve different pairs at different cells, so ownership of the entire label by one pair is unnecessarily restrictive at the level of the core equations. But the existing dynamic proof uses per-pair coordinate witnesses only after taking a limit that isolates all blocks by pair. Separate existence/nonzero-minor statements do not provide a single actual parameter choice with every requested coordinate residual space simultaneously.

Simple warning example: take two one-dimensional pair residual spaces, both supported at the same cell with `c_uv=1`. Each pair's individual core map has rank one, while the shared map from their two-dimensional sum has rank one. Hence an argument asserting that individual nonzero minors automatically make the coupled core full is invalid.

To turn the sharing observation into a theorem on the actual tangent family, one must exhibit one joint nonzero maximal minor on the common pure-head/tail parameter space, or construct a compatible simultaneous residual specialization. A combinatorial cell packing condition alone does not establish that missing premise. The independently assigned full-label limit avoids this issue by making the final matrix block diagonal by pair; a new shared-arm argument must replace that step with an actual proof.

## 4. Dated primary-source update: 25 November 2026 preprint

Checked on 7 December 2026: J. Buczynski and M. Michalek, *The asymptotics of maximal rank of three-way tensors*, arXiv:2611.34052v1, submitted 25 November 2026. Both the 13-page PDF and HTML were accessible; the main statements, cancellation/amplification proof, effective bound and Appendix A were read.

- https://arxiv.org/abs/2611.34052
- https://arxiv.org/pdf/2611.34052
- https://arxiv.org/html/2611.34052v1

Theorem 1.1 establishes maximal rank `abc/(a+b+c) n^2 + O(n^(3/2))` for dimensions `floor(an),floor(bn),floor(cn)` over the reals or algebraically closed fields. Lemma 2.1 uses a smooth zero decomposition with surjective differential. Lemma 3.1 constructs a spanning cancellation of `k^2+k` terms from a unit basis of the split algebra; Proposition 3.2 gives `MaxR(kn1,kn2,kn3)<=r(k^2+k)` from an existing surjective `r`-tuple. The finite equal-dimension bound in (5.2) is `B(n)=min_{1<=s<=n} g(s) ceil(n/s)(ceil(n/s)+1)`, with classical cubic `g`. Appendix A.1 repeats Lickteig's rectangular tangent bound `c ceil(ab/(a+b+c-2))`; A.2 supplies the classical sharp cubic tangent count. These results do not assert the exact general Friedland ceiling.

### Direct arithmetic assessment for the assigned target

The following deductions are our comparison, not additional claims of the paper. Write `N=n1*n2*n3`, `S=n1+n2+n3`. A surjective seed requires `r>=N/(S-2)`. For every positive integer `k`,

`ceil(k^3 N/(kS-2)) <= k^2 r < r(k^2+k)`.

Indeed `k(S-2)<=kS-2`, and `k^2 r` is an integer. Projecting to smaller dimensions cannot increase the expected-rank fraction. Therefore the amplification count, and the finite bound built from it, cannot themselves reach the expected ceiling. Their asymptotic improvement does not close the exact assigned square parent or the outstanding perfect counts.

There is also an intrinsic distinction at a perfect count. In format `a x b x c`, put `N=abc` for the ambient dimension and `D=a+b+c-2` for the tangent-space dimension at a nonzero decomposable tensor. If `r` nonzero decomposable tensors `t_i` sum to zero, then `(t_1,...,t_r)` is a nonzero kernel vector of the summation map `direct_sum_i T_(t_i) -> ambient`. Consequently its rank is at most `rD-1`. When `rD=N`, this nonzero cancellation cannot be regular. This observation concerns nonzero summands and is sufficient to explain why a regular-cancellation construction cannot be transplanted unchanged to a perfect minimal tangent witness.

The preprint provides a useful amplification mechanism and a recent improvement for maximal rank. No exact general-square theorem or newly applicable sharp finite ceiling was found in the accessed statements. This targeted reading is not a complete independent reproof or a literature-wide priority audit.
