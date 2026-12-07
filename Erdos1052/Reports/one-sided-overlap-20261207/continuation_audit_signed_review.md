# Independent review: signed root loss and quantitative half turnover

Date: 2026-12-07 JST. Reviewer: `/root/continuation_audit`.

Scope: independent mathematical review of `even_source_signed_loss.md` and `edit_rigidity_signed_turnover.md`, using complete primary texts of the earlier signed-all-parity, approximate-overlap, and opposed-frontier proofs. The results reviewed are integrated consequences of those originals. They do not prove finiteness, H2, or the original Erdős question. No analytic theorem was newly formalized.

## 1. Necessary continuity correction

The primary all-parity signed proof, blob `35caa8713d1e1ad361ee3d129b6e93d2057c7317`, already excludes proper binary-source inclusion at fixed X when the old exponent is at least 6, the destination exponent is at least 26 and is 2 modulo 4, and both five-exponents satisfy 8 not dividing e. It permits both e parities and does not assume the two direct five-valuations are equal.

Consequently the signed branch a=2 modulo4 is not part of the residual unrestricted even-a inclusion problem. The high dyadic branch and arbitrary incomparable signed supports remain separate. The original approximate-overlap proof, blob `0842e235abbfbf181174d7ccf72300515b3e108d`, also already excludes signed divergent families satisfying its square-root approximate-inclusion condition. Neither old result may be counted as a new discovery of this continuation.

The new true-root estimate needs the signed inclusion obstruction but does not need the separate Matveev/no-carry argument in the all-parity paper. The new fixed-ordered-phase turnover formulation uses the signed phase identities; identifying ordered charges with ordered phases invokes the old no-carry statement.

## 2. Lost true-root corollary: accepted

Write a=2s with s odd and

\[
A_\pm(a)=2^s\pm2^{(s+1)/2}+1,
\qquad R(a)=A_+(a).
\]

The product is `A_+ A_-=2^a+1`. Both factors are odd and their difference is a power of 2, so they are coprime. Every true ordinary source root divides one factor, and every descendant is smaller than its root. Therefore every binary vertex is at most

\[
R(a)=2^{a/2}+2^{(a+2)/4}+1.
\]

For fixed-X endpoints with distinct signed exponents a,a'>=26, the old binary forest cannot be included in the new binary forest. If all old true roots were retained, intrinsic downward closure would imply exactly that inclusion. Thus an actual old true source root p is absent from the new binary forest and p<=R(a). Its factor in F gives

\[
F(D_2\setminus D'_2)-1\ge1/p\ge1/R(a).
\]

Equal forests would imply equal a because X fixes Y and a=Y+H(D2), so that case is excluded as well. The proof remains valid in either ordering of a,a'. When a>a', containment is already impossible from this same charge equality.

If e'=e, the entire five forest is fixed. An old binary prime cannot become a new five prime because it was disjoint from that same fixed forest initially. The missing root is therefore a genuinely lost ordinary prime, and the same inequality applies to F(P minus P')-1. For different e this last conclusion is not asserted: the root might change source colour.

## 3. Sequence quantifier and sharp limiting constant: accepted

Suppose a_j tends to infinity through 2 modulo4, X_j<=K, and 8 does not divide e_j. The inherited five-source bound makes the possible e values finite. Every e value that occurs only finitely often has a last occurrence; taking the maximum of those finitely many last indices leaves a tail in which each occurring e value recurs arbitrarily late.

Fix any old index in this tail with a_j>=26. There are infinitely many later indices with e_k=e_j, and eventually their exponents differ from a_j because a_k tends to infinity. Equal e fixes X as well as D5. Hence

\[
L_j:=\limsup_{k\to\infty}(F(P_j\setminus P_k)-1)
\ge\frac1{R(a_j)}
\]

for every sufficiently late j, even though the whole sequence need not have constant X or e. Finally

\[
\frac{2^{a_j/2}}{R(a_j)}
=\frac1{1+2^{-(a_j-2)/4}+2^{-a_j/2}}\longrightarrow1,
\]

which proves the claimed liminf lower bound 1. No exchange of liminf and limsup is used. The infinite same-e subsequence can depend on the fixed old index, which is exactly what its inner limsup permits.

## 4. Fourth-root turnover constants: accepted with one endpoint correction

For a=4m+2<a'=4m'+2, m>=6, let x=2^-m and x'=2^-m'<=x/2. Assume the ordered phases U_+,U_- agree, not just their product or total X. Set `f_±(x)=1±x+x²/2`.

The identities

\[
f_-(x/2)-(1+x/2)f_-(x)=x^2(1-2x)/8,
\]

\[
f_+(x)-(1+x/2)f_+(x/2)=x^2(2-x)/16
\]

are exact. Their right sides are positive for 0<x<=1/64. Monotonicity of f_- and f_+ then gives the claimed ratios at least1+x/2. Cancelling intersections proves

\[
F(S_-\setminus S'_-)-1\ge x/2,
\qquad F(S'_+\setminus S_+)-1\ge x/2.
\]

For a nonempty subset A of a source forest, `F(A)-1<2|A|/min A`. The old minus half has `|S_-|<=H_-<=a/2`. Thus there is some old signed-discrepancy label at most `2a 2^m`. This bounds one witness, not every label, and it does not yet identify it as genuinely absent from the full new support.

The inherited bounded-charge tail applies to any subset of the actual complete binary forest, without downward-closure or vertex-count assumptions. At `R=m+X+6`, `ell=bitlength(R)`, and `t=m+ell+4`, its excess bound is strictly less than x/2, so both signed discrepancy sets have a witness at most2^t. The universal upper cutoff is

\[
\boxed{2^t\le32(m+X+6)2^m.}
\]

The draft's strict upper sign was corrected to <=. Indeed `2^ell<=2R`, with equality when R is a power of2, for example m=6,X=4,R=16. The tail excess remains strictly below x/2 because `R<2^ell` and `ell<=R`. This endpoint correction does not affect the turnover theorem.

## 5. Genuine loss versus migration: accepted

Only when e'=e, define

\[
U_-=S_-\setminus P',\quad
V_+=S'_+\setminus P,\quad
C=S_-\cap S'_+.
\]

The fixed five forest gives the disjoint decompositions

\[
S_-\setminus S'_-=U_-\sqcup C,
\qquad S'_+\setminus S_+=V_+\sqcup C.
\]

If `F(C)-1<x/5`, the lower bounds of Section4 imply, separately for U_- and V_+,

\[
F(\cdot)-1>
\frac{1+x/2}{1+x/5}-1
=\frac{3x/10}{1+x/5}\ge x/5.
\]

Therefore the precise alternative is migration excess at leastx/5, or both genuine old loss and genuine new gain excess at leastx/5. It is invalid to suppress the migration alternative. With changing e, additional binary/five migration classes enter, so this particular decomposition is not claimed.

## 6. Terminal limits and scope

As the later exponent tends to infinity at the fixed ordered phase, the ratio lower bounds tend to `1/f_-(x)` and `f_+(x)`. Both strictly exceed1+x:

\[
(1+x)f_-(x)=1-x^2(1-x)/2<1,
\qquad f_+(x)=1+x+x^2/2>1+x.
\]

Thus the manuscript's strengthened limiting signed-turnover statement is correct. Under pointwise signed membership stabilization, the finite old minus set has an eventually constant discrepancy subset. That subset has positive abundance excess and may consist partly or wholly of primes that migrate to the plus half. Nothing here gives generic uncoloured containment or excludes arbitrary incomparable families.

## Primary inputs and verification scope

- Full signed-all-parity original: blob `35caa8713d1e1ad361ee3d129b6e93d2057c7317`.
- Full approximate-overlap original: blob `0842e235abbfbf181174d7ccf72300515b3e108d`.
- Full opposed-frontier-replacements original: blob `d1af0006fec51dd70775788594a8772fff7e21ce`; Section2's tail bound is used here, not an identification of its path-ratio signs with the arithmetic signed factors.
- Full current `even_source_signed_loss.md` and `edit_rigidity_signed_turnover.md` read. The latter's endpoint correction was communicated and incorporated.

The review checks the universal algebra and quantifiers against the original hypotheses. It does not claim actual H2 examples in the finite control sets or an independent replay of every historical analytic certificate. No remote mutation was made.

## Final scope update: phase equality without an eight-divisibility restriction

The final manuscript broadens the phase-assumed turnover theorem: (P) itself suffices, with no condition on 8 dividing e or e'. This broadening is accepted. Equal phases imply equal W and z=s-H separately by unique factorization at 5 and 2, so the whole transfer X agrees. For the old minus half, `U_-=f_-(x)F(S_-)<2` and W_->=0. A negative integer z_- would force `5^W 2^(-z_-)>=2`; hence z_->=0 and H_-<=s. This supplies the old witness count elementarily, without no-carry or Matveev.

Likewise, bounded X<=K gives a finite set of possible ordered phases directly: `1/2<U_±<3`, integer `0<=W_±<=K`, and integer z restrict z to `-1<=z<=3K+1`. Subsequence extraction can therefore fix the phases without first invoking no-carry. The inherited no-carry result remains an optional sufficient criterion allowing equality of ordered charges alone to fix the phases in its stated 8-not-dividing-e domain.

One dependent draft sentence also needed correction after this broadening. The new PLUS half only has the elementary bound `H'_+<=s'+1`, since `U'_+<3` permits z'_+=-1. Thus its optional count-only witness bound is `q<=(2a'+4)2^m`, rather than the formerly stated `2a'2^m`. The old-minus bound and the two-direction tail cutoff are unchanged. This correction was communicated to the author before publication.

The corrected final manuscript was read and independently hashed: `edit_rigidity_signed_turnover.md`, 9,746 bytes, Git blob `98f07f5e0d59479e2f022419788aaed4ae7dfe33`, SHA256 `aea15a614e906284a42d513172490a765f11cd61e7eae79296d247a630407c5a`. This exact final version is accepted with the broader phase-assumed scope above. No optional regression was rerun for this paper-proof delta.
