# Hargrave 2026: primary-source audit and the fixed-X boundary

Audit date: 2026-12-06 (Asia/Tokyo). Reviewer: independent literature subagent. This is a focused audit of a newly located preprint and its source bundle, not a claim to have re-read all literature on Erdős #1052. No repository publication, author contact, or independent Lean build was performed.

## 1. Identification and version control

The primary artifact exists. The initial lead was Mason Hargrave, *Unitary perfect numbers with nearly squarefree odd part*, paper version 1, dated 2026-12-01, contained in Zenodo record **24713536**. The latest version returned by the Zenodo API on this audit was record **24734755**, published 2026-12-02, containing **paper version 2 and snapshot/bundle version 6**. The PDF still bears the date December 1, 2026; the repository version and paper version are different numbering systems.

Primary URLs:

- Latest record: <https://zenodo.org/records/24734755>.
- Version DOI: <https://doi.org/10.5281/zenodo.24734755>.
- Concept DOI: <https://doi.org/10.5281/zenodo.24709184>.
- Metadata API: <https://zenodo.org/api/records/24734755>.
- Paper v2: <https://zenodo.org/api/records/24734755/files/unitary-perfect-nearly-squarefree-v2.pdf/content>.
- Statement v6: <https://zenodo.org/api/records/24734755/files/STATEMENT.md/content>.
- Bundle v6: <https://zenodo.org/api/records/24734755/files/erdos1052-v6.zip/content>.
- Earlier paper-v1 record: <https://zenodo.org/records/24713536>.
- Author's community-tree reduction: <https://github.com/lefttosolve2/open-math-agents/pull/171716> (a case split and status reduction; its merge is not a verification of every claim in the paper).

The ordinary search/open browser returned access errors for the Zenodo content. Direct HTTP retrieval of the public API and files succeeded. All three latest files match the MD5 digests supplied by the Zenodo metadata. The metadata identifies Hargrave, Mason, ORCID 0000-0003-2004-2761, resource type Software, and CC-BY-4.0. It reports version index 5 and `is_last: true`; these values are as observed, not a guarantee against later revisions.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| paper v2 | 705669 | `00bd7380e869ecb12d4fb2d0842d71a3e7d56d2bd571bc550dbc490f74e7c870` |
| STATEMENT v6 | 91788 | `20c03cc2d179253a8928017a3ef4b8ef93940530fae56e672bbfdd6d7eb8cd05` |
| bundle v6 | 31330505 | `2be3a82e92a8400b17bae8920a741c6c091601078104708dff36ee02428fa4d5` |

Local primary copies: `ancestor_order_hargrave_v2.pdf`, `ancestor_order_hargrave_v2.txt`, `ancestor_order_hargrave_statement_v6.md`, `ancestor_order_hargrave_bundle_v6.zip`, and `ancestor_order_hargrave_latest_metadata.json`, all in `/workspace/scratch/2206ad84c29d/`. Selected bundle files are extracted under `ancestor_order_hargrave_bundle_read/`. Their contents were read as data; no downloaded code was executed.

The news story which led to this source incorrectly expands S. W. Graham as Ronald Graham. The paper's bibliography correctly gives **S. W. Graham**. Use the primary paper and source bundle for mathematical claims.

## 2. Main scope: what the new version does and does not settle

Write a UPN as

\[
n=2^a\prod_p p^{e_p},\qquad
K=\prod_{e_p\ge2}p^{e_p}
\]

with the product for K restricted to odd primes. The headline theorem is a classification for **\(\Omega(K)\le3\)**, not arbitrary K and not arbitrary exponent of 5. The paper and v6 statement report:

| Claim | Author's status in v2/v6 | Relevance to the present H2 branch |
|---|---|---|
| \(\Omega(K)\le3\): only \(6,60,90,87360\) | Lean, no hypotheses (`Row6.theoremP23_unconditional`) | Does not cover \(K=5^e,e\ge41\) |
| \(K=p^4\): only Wall's number | Lean with explicitly stated computed hypotheses; also independently reimplemented computation according to author | Does not cover H2 |
| \(K=p^5,p^6,p^7,p^8\): impossible | Computer assisted, with the stated Lean inputs | Does not cover H2 |
| One repeated prime z, \(7\le z<2100\), arbitrary exponent | Restricted residual list and lower bounds for a; computer assisted | Repeated prime 5 is expressly separate |
| One repeated prime 5, arbitrary e | Theorem 9.3 gives structural and congruence restrictions | **Open** for \(e\notin\{1,2,4\}\) |
| General finiteness of UPNs | Open | Unchanged |

The upgrade from paper v1 to v2 removes hypotheses from the repeated-square classification and excludes the previously open \(3^5,3^7\) cases. It does not close the free-exponent 5 case. The paper expressly acknowledges the community-tree branch with \(e\ge41\), and observes that the tree already excludes a 2-adic exponent class which its own tables leave open. These are overlapping partial reductions, not a new proof of H2.

An independent rebuild of the advertised Lean result has **not** been done here. In particular, the paper reports that its largest square-case certificate elaboration used 547 GB and over two hours. The present audit should not be described as reproducing that result.

## 3. Exact 5^e statement and comparison with H2

The setting of paper §9.2 is precisely

\[
n=2^a5^e\prod_{p\in S}p,
\quad a,e\ge1,
\quad S\subset\{\text{primes}\}\setminus\{2,5\},
\]

with S finite and all its exponents one. Here e=1 yields 60 or 87360, e=2 yields no example, and e=4 yields Wall's number. Theorem 9.3 concerns the other exponents.

The theorem first makes six cases and then excludes two. Its remaining cases are:

- \(\alpha\): a odd and e even.
- \(\beta\): e odd and \(a=2m\), m odd, \(5\nmid m\).
- \(\delta\): e even, \(v_2(a)\ge5\), with the distinguished ordinary prime congruent to 2 modulo 3 occurring as a Fermat-type source root.
- \(\varepsilon\): e even, \(a=2m\), m odd, \(5\nmid m\), with that distinguished prime not a source root.

It also gives forced stems and the restrictions

\[
v_2(e)\in\{0,1,2,10,12\}\quad\text{or}\quad v_2(e)\ge14,
\]

and, if \(d\le600\), \(d\mid e\), and e/d is odd, then

\[
d\in\{1,2,4,556\}.
\]

Theorem 9.3 is not fully formalized in Lean: the status is written proof combined with the specifically listed computer-assisted inputs. The author reports independent reimplementations for those inputs; this audit has not rerun all of them. The two additional closure hypotheses HZ(5) and HP(5) are explicitly **unproved**.

The present repository's exact H2 already assumes \(e\ge41\), exclusions on e, exclusions on a, and \(8\nmid e\). Consequently the broad v2(e) exclusion above does not supply a new bound in this branch: H2 already has \(v_2(e)\le2\). Some divisor exclusions from the d≤600 table may strengthen its residue filter, but they do not bound e or a. One must compare the individual certified table entries before importing such a filter.

The H2 assumption `Odd e → e % 6 = 1` remains an implication. Neither H2 nor Theorem 9.3 permits deleting the even-e cases.

The paper further displays relaxed configurations satisfying the constraints used in its mass bound while their product exceeds the needed threshold. This is an obstruction to closing that particular system of necessary conditions; it is not a counterexample to UPN finiteness and does not assert that every constraint from the present repository is satisfied.

## 4. The w parameter is exactly the present X

Sources read: bundle `proofs/frontier-z3/PROOFS.txt` §§0–3, `proofs/frontier-2a/PROOFS.txt` §§0–1 and §6; paper §4; `lean/WParam.lean` and the supplied `lean/WParam.out`.

For a fixed odd prime z, let \(F_z(N)\) be the forced ordinary-prime forest of N, treating 2 and z as unlimited source labels. A number N is z-tame when every ordinary prime occurs exactly once in

\[
N\prod_{x\in F_z(N)}(x+1)
=2^{\beta(N)}z^{\gamma(N)}\prod_{x\in F_z(N)}x.
\]

For \(A=2^a+1\), \(Z=z^e+1\), the exact UPN equation gives disjoint forests and

\[
\beta_A+\beta_Z=a+1,
\quad\gamma_A+\gamma_Z=e,
\quad w:=\gamma_A=e-\gamma_Z\ge1.
\]

It follows that

\[
z^w<2^{\beta_Z}<2z^w,
\quad\beta_Z=\lfloor w\log_2z\rfloor+1,
\quad a-\beta_A=\lfloor w\log_2z\rfloor.
\]

For z=5, the correspondence with the current notation is exact:

\[
\boxed{w=X=k_{*,2}=d_5},\qquad
\boxed{\beta_Z=Y+1},\qquad
\boxed{a-\beta_A=Y}.
\]

In particular, w counts the 5-factors supplied by the entire binary source forest, including \(v_5(2^a+1)\). It is not just the number of 5-charged vertices.

### Fixed-w finiteness and effectivity

Theorem 2 of `frontier-z3/PROOFS.txt` proves, for every fixed z and w, that all finite Z-configurations

\[
(z^e+1)\prod_{x\in F}(x+1)
=2^\beta z^{e-w}\prod_{x\in F}x,
\qquad\beta=\lfloor w\log_2z\rfloor+1
\]

can be enumerated by a finite search. Its proof is an effective finite-depth, finite-branching argument, not merely a nonconstructive compactness statement.

Each vertex pays at least one factor 2, so there are at most \(\beta-1\) vertices. For an increasing prefix of product ratio \(\rho\), at most rem more vertices remain and

\[
P_w:=2^\beta/z^w=(1+z^{-e})\rho(F).
\]

Any extension's first vertex x must satisfy

\[
P_w\le\rho(1+1/x)^{\mathrm{rem}+1}
\le\rho\exp((\mathrm{rem}+1)/x).
\]

When \(\rho<P_w\), this gives the rational usable bound

\[
x\le\frac{\mathrm{rem}+1}{\log(P_w/\rho)}
\le(\mathrm{rem}+1)\frac{P_w}{P_w-\rho}.
\]

There are finitely many candidates \(2^b z^jD-1\) below that bound; D ranges over subsets of the current open vertices. The root-product identity checks completed configurations. The empty-forest possibility is covered by the completion test. Thus the proof does imply a computable finite list of e for each fixed w. It does **not** give a bound on w itself.

The stated completed enumeration for z=5 and \(w\le15\) produces e=1 at w=1, e=2 at w=2, e=4 at w=3, and none for 4≤w≤15. This computation has the author's independently reimplemented status. The corresponding A-side has only

\[
|F_5(2^a+1)|\le a-\lfloor w\log_25\rfloor,
\]

which is unbounded with a even when w is fixed. The source explicitly identifies this asymmetry and leaves the fixed-w A-side unresolved. This is the same boundary as the present fixed-X binary escape problem; fixed-w Z-finiteness must be cited as existing work.

## 5. Paper §11: precise compactness and chain statements

Sources read in full for the relevant arguments: paper §11; bundle `proofs/global/PROOFS.txt` §§0–2; `proofs/global/iec/PROOFS.txt` §§1–6; the associated ERRATA entries; paper Appendix A's trust boundary; chain theorem signatures and supplied logs.

### 5.1 Uniform tail and the exact limit

A finite or infinite configuration (K,T) satisfies unique ordinary-prime demand and the finite prime-power demand bounds at the primes dividing K. The explicit tail estimate depends only on a bound for \(\omega(K)\). For an **integer** cutoff L≥6 it has the form

\[
\prod_{c>L}(1+1/c)\le\exp(\theta_k(L)),\qquad\theta_k(L)\longrightarrow0.
\]

The author proves this by covering the vertices above L with parent chains based at their lowest large member. A bottom with an ordinary small child is charged injectively to that child. A bottom without such a child is smooth over 2 and the at most k repeated primes. The latter candidates have a uniform polylogarithmic counting bound; geometric chain growth controls the remaining tail.

For distinct UPNs with \(\omega(K_i)\le k\), Proposition 11.1 / global Theorem 2 extracts a subsequence on which every odd-prime exponent converges in \(\{0,1,2,\ldots\}\cup\{\infty\}\). It obtains

\[
\rho(K_\infty)\rho(S_\infty)=2,
\]

with \(S_\infty\) infinite. Primes whose exponents tend to infinity become unlimited-demand phantom primes, with no nontrivial limiting abundance factor. Repeated primes may escape to infinity and disappear from the limit. If all exponents are bounded, no phantom is introduced.

The bundle additionally takes a profinite subsequence \(a_i\to\widehat a\). For each fixed odd q, the root condition \(2^{a_i}\equiv-1\pmod q\) depends only on the stabilized class modulo \(\operatorname{ord}_q(2)\). A q satisfying the limiting root congruence occurs in the limiting support or among the repeated/phantom labels. This observation is already in global Theorem 2(d).

For fixed finite K, a positive uniform gap below 2 for finite configurations is equivalent to the absence of an infinite exact configuration. This is a written compactness theorem, not an established absence theorem for every K. In particular it does not assert IEC(5^e) for every e.

### 5.2 Normal form: the hypotheses which must be retained

For a **fixed finite K and no unlimited phantom primes**, only finitely many vertices demand a prime dividing K. After these special vertices and the ordinary prime factors of \(\sigma^*(K)\) have occurred, enumerate T increasingly. Let O be the unconsumed ordinary vertices. Each next vertex has

\[
x+1=2^b\prod D,\quad D\subset O,
\qquad O'=(O\setminus D)\cup\{x\}.
\]

The cases |D|=0, 1, or at least 2 are respectively a Mersenne prime, a cap of one open vertex, or a merge. If T contains only finitely many Mersenne primes, no further |D|=0 step occurs. Then |O| is eventually nonincreasing and can decrease only finitely often; all sufficiently late steps are caps. Thus the remainder is a finite disjoint union of prime chains

\[
y_{j,i}=2^{b_{j,i}}y_{j,i-1}-1.
\]

The assumption that T contains finitely many Mersenne primes is essential to this conclusion. Fixed X or a finite 5-demand budget alone does not supply it: a Mersenne leaf has zero 5-demand.

### 5.3 Single-chain exclusion

For a chain, with \(s_i=b_1+\cdots+b_i\),

\[
\lambda=y_0-\sum_{i\ge1}2^{-s_i},
\quad y_i=2^{s_i}\left(y_0-\sum_{j\le i}2^{-s_j}\right),
\quad\prod_{i\ge1}(1+1/y_i)=y_0/\lambda.
\]

If all chain members are prime, the exponent sequence cannot be eventually periodic and \(\lambda\) is irrational. The proof uses a large prime q from the chain itself as modulus: an eventual affine periodic recurrence produces a later, larger chain member divisible by q, a contradiction. The Lean file also gives a proof through a finite-state recurrence under the assumption that λ is rational.

For a finite collection of terminal chains, exactness gives a rational product relation

\[
P\prod_j\lambda_j=2^N.
\]

Finite chains have rational λ; an infinite chain has irrational λ. Therefore exactly one infinite chain is impossible. **Two or more infinite chains are expressly left open**, since a product of irrational positive reals can be rational. An infinite-Mersenne alternative is also left open.

### 5.4 Verification level

`Chain.lambda_irrational`, `Chain.no_single_chain`, the chain algebra and product-limit theorem are present in `lean/Chain.lean`. Its supplied log reports only `propext`, `Classical.choice`, and `Quot.sound`. The WParam log likewise reports those axioms for the matching identities. This confirms the contents of the distribution, not an independent kernel run by this reviewer.

The compactness theorem, configuration normal form, and reduction from a limit configuration to the chains are **paper proofs**. Appendix A explicitly excludes §11 compactness from the Lean trust scope. It would be incorrect to describe all of §11, or fixed-w finiteness, as independently machine-verified here.

## 6. Corrections and qualifications found in the supplied ERRATA

The bundle deliberately preserves dated working files. Its `ERRATA.md` and latest `STATEMENT.md` take precedence over them.

1. Global Lemma 1's per-bottom bound \(2/L\) is valid for integer L. For a real cutoff use \(2/(L-1)\). The limiting conclusion is unchanged.
2. The old assertion “bounded number of repeated primes plus tameness-finiteness for each fixed repeated-prime set implies #1052” is withdrawn as unproved: the repeated primes themselves can escape to infinity. This does not directly obstruct a fixed repeated prime 5, but it must not be quoted as a theorem for all UPNs.
3. The speculative converse reconstruction from disjoint terminal chains additionally needs new chain members to avoid the finite initial configuration and the prime factors of \(\sigma^*(K)\).
4. The 5-tame hypothesis in Lemma 9.2 / Lemma P is essential. Without it, the claimed prime residue restriction is false, for example because 17 divides \(5^8+1\).
5. The v6 classification and certification status supersede older “pending” annotations inside working files.

The proof steps in §§5.1–5.3 appear sound under these qualifications. This focused check does not certify every computation or every lemma elsewhere in the bundle.

## 7. Consequences for the current research plan

The following should be treated as existing prior work, not claimed as newly discovered here:

- Two-source forced-forest decoupling and the one-parameter matching identities.
- Effective finite enumeration of the five-source forest for every fixed X=w.
- Uniform tail control with a bounded number of repeated primes, exact diagonal limits, and the profinite source-root observation.
- Fixed-K normal form using open vertices, caps and merges.
- Irrationality of an infinite pure binary prime-chain invariant and the exclusion of one infinite terminal chain under the stated finite-Mersenne assumption.

The narrower issue currently being explored remains open in the inspected sources: an ordinary prime can remain in a diagonal limit while its finite-solution parent moves to infinity. Global Theorem 2 records stable local child structure and a profinite source-root implication; it does not classify every limiting component according to a stable source root, an escaping parent boundary, or an infinite ancestor ray. A rigorous formulation of such a boundary could be a useful addition, but no contradiction follows merely from writing it down.

For fixed X, Z-side finiteness allows a further subsequence with e fixed. One then has a fixed-K exact configuration and may use §11. The surviving cases include multiple infinite cap chains or infinitely many Mersenne additions. To close the fixed-X binary escape, one would need a new exclusion or a new use of the exact binary source equation that rules out the remaining configurations. Neither the present audit nor Hargrave's Theorem 9.3 supplies that step.

**Audit conclusion:** the new primary source is real and highly relevant; it must be added to the prior-work ledger. It materially overlaps the current limit and single-chain direction. It does not prove general finiteness, the free-exponent 5 classification, H2, or fixed-X binary escape. Use its corrected hypotheses and its explicit distinction between paper proofs, computer-assisted claims, and Lean components.

## 8. Additional earlier primary source located during final cross-check

Jennifer DeBoer, *Non-Existence of Certain Unitary Perfect Numbers*, Pi Mu Epsilon Journal 9(9), Fall 1993, pp.601–606, was obtained from the publisher during the final historical check. It classifies the repeated part 3² with squarefree remaining odd part, yielding only 90. The full bibliographic and scope audit, including the harmless display typo in the last bound, is in [DEBOER_1993.md](DEBOER_1993.md). This earlier result prevents a general claim that going beyond squarefree odd part began in 2026. It does not by itself classify every repeated prime square, arbitrary 5^e, or H2. This addition does not alter the exact attribution of the Hargrave results audited above.
