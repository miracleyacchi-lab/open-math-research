# Independent audit of the square-root surplus detector theorem

Review date: 2026-12-08 JST.

## Verdict

PASS as a mathematical review of the extension, conditional on the explicitly
frozen actual radial equations, reconstruction, and Borel/openness inputs.
No blocking gap was identified in the new square-root-surplus proof.
This is not a Lean kernel verification, an independent replay of every older
dependency, or a proof of the full Friedland parent.

The reviewed geometry source was not edited. The exact version reviewed is:

- Source: round3/geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md
- SHA-256: 349774b13813980149ed276519bf1f03bdb2f5e625d968ba4baea775b562efd8
- Length: 532 lines.
- Hash checked before and after the reading.

## 1. Frozen sources read

| Source | SHA-256 |
|---|---|
| next_round/geometry/FULL_GAMMA_STAR_CORE.md | aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286 |
| next_round/geometry/HIGHER_OVERFLOW_FORMULA.md | 9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6 |
| next_round/root/OPENNESS_TRANSFER.md | 3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24 |
| next_round/root/PARENT_QUANTIFIERS_AND_GRID.md | a50e7b5fb6c4b9268a542b2db368198213a7465256b40c6e029ec1be5f92c2b4 |
| next_round/geometry/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md | 2effd3cd29ca44f8fef5c39f70ff639d5369d3a1d65a7aa0fe0d8f8039552f57 |

The new proof and the relevant frozen sources were read directly.
The existing finite control script was inspected for scope, but no repeated
large enumeration was substituted for the mathematical arguments below.

## 2. Statement, cap, and coverage of every admissible surplus

The parameters are
\[
a=2s+1=2\rho+3\ge49,\quad s=\rho+1,\quad
k=(a+\gamma)/4,\quad\delta=a-k.
\]
The new claim concerns every positive \(\gamma\) with
\(a+\gamma\equiv0\pmod4\) and \(\gamma\le\rho+T_\rho\).

The integer cap is correct:
\[
T_\rho=\max\{t\ge0:t(t-1)<\rho,\ 3t+13<\rho\}
=\min\left(
\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor,
\left\lfloor\frac{\rho-14}3\right\rfloor
\right).
\]
For the quadratic condition, strict inequality is equivalent to
\(t(t-1)\le\rho-1\), explaining \(4\rho-3\).
For the linear condition, \(3t+13<\rho\) is equivalent to
\(3t\le\rho-14\). For \(\rho\ge23\), \(t=3\) is available.

The uniform first-reserve bound is valid:
\[
\rho+9-5T>(T-3)^2\ge0
\quad\Longrightarrow\quad
5\gamma<6\rho+9=3a.
\]
Hence \(\delta\ge\gamma\), with the required shear contradiction using
\(\delta+1>\gamma\). This is not an assumption of a larger first reserve
than \(\operatorname{Ann}(M)\).

Coverage is genuinely at every admissible \(\gamma\), not just the maximum:

- reserved-only planes with projection size \(n\le s-3\) use ordinary groups;
- reserved-only planes with \(n\ge s-2=\rho-1\) use the new response/incidence construction;
- star-containing planes have \(\gamma\ge s\), hence \(1\le t=\gamma-\rho\le T\),
  and use the stripe construction.

These cases exhaust the invariant planes. There is no intermediate missing
projection-size band. Congruence rounding
\(G(a)=\rho+T-((a+\rho+T)\bmod4)\) gives the largest allowed level.
Since \(T\ge3\), it also includes the frozen top level \(\rho+(s\bmod4)\).
For large \(\rho\), the quadratic cap is active and gives
\(G(a)-\rho=\sqrt{\rho}+O(1)\).

## 3. Borel confinement and the star classification

The group fixes the ordered mixed first vectors and both long stars.
If an invariant plane contains a tensor with nonzero contraction on the
mixed first span, shears produce a \(\delta\)-dimensional space in the
first annihilator, independent of the original tensor. Its dimension is
at least \(\delta+1>\gamma\), a contradiction.

Within
\(\operatorname{Ann}(M)\otimes B^*\otimes C^*\), the full core tangent
conditions exclude exactly the star-star coordinate. The remaining tangent
arms are killed by the first annihilator. The independent torus characters
and triangular groups give the asserted coordinate lower ideals.

The numerical range implies \(\gamma<2s-1\). Therefore:

- a B-star cell forces its entire \(s\)-cell lower stripe;
- a positive first or opposite long index would force at least \(2s\) cells;
- a B-star stripe and a C-star stripe together require \(2s-1\) cells.

Thus a star-containing invariant plane has exactly one star cell and the
specified ordinary extras. No omitted star direction is hidden in a reserve
assumption.

## 4. Ferrers orientation and actual slots

For \(n=\rho+u>\rho\), \(1\le u\le T\) gives
\[
u^2<\rho+u=n
\]
because \(u(u-1)<\rho\). If both Ferrers width and height were at most \(u\),
there would be at most \(u^2\) cells. Transposing if needed yields
\(w\ge u+1=n-\rho+1\). For \(n\le\rho\), \(w\ge1\) suffices.
This is valid at the strict boundary \(\rho=T(T-1)+1\) as well.

For row lengths \(\lambda_0=w,\lambda_1,\ldots\), the offsets
\[
z_l=\rho-1-l,\qquad b_0=0,\qquad
b_i=\sum_{v=1}^{i}\lambda_v
\]
are distinct. The maximum B offset is \(n-w\le\rho-1\). Row zero gives the
interval \([\rho-w,\rho-1]\); each following row gives
\([\rho+b_{i-1},\rho+b_i-1]\). These intervals join without repetition.

The full-width shift is necessary and handled correctly. If \(w=\rho\),
all B offsets increase by one, and
\[
\max b_i=n-\rho+1\le T+1\le\rho-1.
\]
Since \(n<2\rho\), no second row has width \(\rho\). Thus the only selected
\(L=3\) cell has the shifted B offset \(b=1\), where
\(\lfloor(3+(1\bmod2))/2\rfloor-1=1\). Its coefficient is nonzero.

All selected powers are genuine slots in the frozen lists:
\[
s+1\le p\le2s-1,\qquad3\le L\le s+1.
\]
Unused coordinates can be assigned the unused powers; no duplicate or
additional tail coordinate is required. Transposition swaps the actual
long factors, which is permissible in the full actual-head family.

## 5. Exact responses, independence, and node support

The new proof uses the actual remainder-based formula from the frozen
higher-overflow note, not the formal moment sequence beyond its range.

For \(N=p+L-2\), the three cases are correctly retained:

1. a nonzero multiple of \(T^N\) for \(N\le a-2\);
2. \(dT^{a-1}-1\) for \(N=a-1\), including \(d=0\);
3. a positive multiple of \(T^{N-a}(1-T)\) for \(N\ge a\).

All degrees remain within the frozen range \(s+2\le N\le3s-2\).
For the high-projection construction, the consecutive interval contains
\(a-1\): its lower endpoint is \(A=a-w\), or \(A=s+3\) after the
full-width shift, and its upper endpoint is at least \(a-1\).

The high monomials and the overflow low degrees are disjoint. The special
column is independent by its unique \(T^{a-1}\) coefficient when \(d\ne0\).
When \(d=0\), evaluation at \(T=1\) separates its nonzero constant from the
overflow polynomials divisible by \(1-T\). The overflow polynomials themselves
are independent by their distinct highest degrees. Thus the \(n\) projection
responses are independent.

The coefficient gap has exactly
\[
g=a-n-1
\]
positions: the largest possible low degree is \(A+n-a\), and the first high
degree is \(A\). This includes the case where the interval ends at \(a-1\)
and the constant is the only low-degree contribution.

For \(Q_a(T)=T^a+T-1\),
\[
Q_a(T)/(T-t_i)=
T^{a-1}+t_iT^{a-2}+\cdots+t_i^{a-2}T+(t_i^{a-1}+1).
\]
Consequently the claimed Lagrange coefficient formula is valid precisely for
degrees \(d\ge1\), which is where the gap lies. Any at most \(g\) nonzero node
values would satisfy an invertible consecutive Vandermonde subsystem, a
contradiction. The minimum support is therefore at least \(a-n\).

Multiplication by \(t_i^{-3}\) preserves support. The proof does not require
the final space \(F\), after arbitrary first covectors are introduced, to
retain this polynomial gap; the gap is used only to choose those covectors.

## 6. First covectors and the lower-projection branch

For the higher first levels, \(W_i\subset W_0\) follows from lower closure.
Their dimensions sum to \(E=\gamma-n\). Since \(a-n>E\), deleting the union
of at most \(E\) selected nodes preserves injectivity on every \(W_i\).
Successive disjoint coordinate restrictions of full rank therefore exist.

The indicator choices for \(\alpha_i\), with \(\alpha_0=\mathbf1\), make
\[
W_0\oplus\bigoplus_{i>0}\operatorname{diag}(\alpha_i)W_i
\]
direct: first restrict a relation outside the selected nodes and then within
each selected set. This witnesses a nonempty response-independence open.

The independent transversality open is correctly witnessed by
\(\alpha_i=T^{3i}\). The exponents for \(U,DU\) and \(U,D^2U\) are distinct
and at most \(3T+5<a\). Intersecting these two nonempty opens in the same
affine space with \(\alpha_0=\mathbf1\) is legitimate.

For \(n\le s-3\), the ordinary source's stated theorem uses the stronger
sufficient condition \(s\ge\gamma+3\), but its actual proof extends as claimed:
the selected offsets satisfy \(b+L\le n+3\), so the needed scalar condition
is \(s\ge n+3\). The hierarchical weights can still use a separator
\(M\ge\gamma\), and all first covectors fit because \(\delta\ge\gamma\).
The one-, three-, and zero-residual ordinary groups only require the
integrality \(a+\gamma\equiv0\pmod4\) and \(5\gamma\le3a\).
Thus this use of the frozen construction for \(\gamma>\rho\) does not
silently invoke an inapplicable weaker theorem.

## 7. Incidence bounds and strict inequalities

For reserved-only planes, the four vectors modulo \(U\) are
\[
D^3v,\ D^4v,\ v+P,\ D^2(v+P).
\]
The frozen bounds remain valid for an arbitrary fixed \(\gamma\)-dimensional
space \(F\); they do not depend on the old constant bound \(\ell\le5\).

- Rank four has projective dimension at most \(a+\gamma-1<4k\).
- Ranks two or three have dimension at most \(\gamma+\ell+6\).
  A nonzero relation polynomial \(AT^3+BT^4+C+ET^2\) has at most four node
  zeros; counting its projective coefficients, the \(F\) parameter, the
  \(U\) parameter, and its kernel gives the stated bound.
- Rank one has dimension at most \(2\ell+3\). The two pair polynomials
  \(T^3(A+BT)\) and \(C+ET^2\) have at most one node zero each; distinct
  squares are essential for the latter assertion.
- Rank zero is empty by \(U\cap DU=U\cap D^2U=0\).

Each rank-\(r\) unknown imposes \(kr\) independent linear conditions on
the ordered rows of \(X\in(U^\perp)^k\). The new uniform inequalities are
strict:
\[
\ell+6\le T+8<
\frac{\rho+3-T}{2}\le\frac{a-\gamma}{2}=2k-\gamma,
\]
and, in the high-projection branch,
\[
k\ge\frac{3\rho+2}{4}>2T+7\ge2\ell+3.
\]
The first follows exactly from \(3T+13<\rho\).
The second uses \(\gamma\ge n\ge\rho-1\) and
\(3\rho+2>9T+41>8T+28\).
Thus no equality case is lost at the cap.

The augmented square matrix has \(a+\gamma=4k\) rows and columns.
Its injection forces \(\operatorname{rank}X=k\), because its rank is at
most \(4\operatorname{rank}X\). It also gives homogeneous injection and
the full residual quotient dimension \(\gamma\).

## 8. Star stripe audit

The B-slot powers \(p_b=a-2-b\) list the inherited reserved B powers in
reverse order. With the base C power \(4\), they give degrees
\(s+3,\ldots,a\). Extra column heights \(\lambda_c\), of total \(e\le t-1\),
and powers \(4+\sum_{v\le c}\lambda_v\) append the successive intervals.
The resulting degree interval is \(s+3,\ldots,a+e\), with
\(n=\rho+e\), and still lies within the inherited overflow range.

There are \(E=t-1-e\) higher first-level ordinary cells.
The same support argument gives all \(\gamma-1\) ordinary columns.
The extra open conditions
\[
U\cap DU=0,\qquad
U\oplus D^2U\oplus\langle D^4\mathbf1\rangle\ \text{direct}
\]
are nonempty: the exponents \(3i,3i+2,4\) are pairwise distinct and below \(a\).

The star response is correctly
\((0,0,-XD^2\mathbf1,0)^{\mathsf T}\).
Its last zero comes from cancellation with the actual mixed core-tail
correction, not omission of that correction. The inherited star identity is
used at \(L=4\), which is within its valid range \(3\le L\le s-1\).

The rank-two/three bound is unchanged. The rank-one bound becomes
\(2\ell+4\), accounting for the additional star scalar, and is strictly
below \(k\). At rank zero, \(v=0\), and
\(P-\lambda D^2\mathbf1\in U,\ D^2P\in U\) together with the direct-sum
condition force \(\lambda=P=0\).
The C-star case is the full actual-factor swap.

The separate linear-range stripe lemma is also consistent:
the last two conditions in its (25) are exactly
\(\gamma+t+6<2k\) and \(2t+4<k\). For \(\rho\ge37\), the claimed
range \(5t\le\rho+9\) implies both. The document correctly does not promote
this stripe-only extension to universal detection beyond the Ferrers cap.

## 9. A single fixed tuple, deformation, and quantifiers

Every witness uses full-rank \(X\) and independent chosen covectors in
its actual first annihilator. A simultaneous change of basis can send the
ordered mixed first vectors to a fixed ordered independent tuple and the
chosen annihilator covectors to designated coordinate covectors. Extending
these covectors to a basis of the annihilator supplies the required
compatible bases. The pure factors are transported at the same time.
Thus all invariant-plane witnesses belong to one fixed mixed star tuple.

The bad locus in \(\operatorname{Gr}(\gamma,K_*)\) is closed, being the
intersection of augmented-minor rank-failure loci for fixed admissible
heads. It is group-invariant because the full actual-head family is stable
under the action. Borel fixed-point reduction therefore applies to the
entire core conormal, not merely its unused sector.

The unrestricted deformation is an application of the frozen relative
Grassmannian theorem. The number of raw strip columns remains fixed, and
all core-tail terms remain in the raw matrix. It transfers
“for every subspace, some head” and does not assert that a single head works
on every subspace.

The expected-core-rank hypotheses hold:
\(1\le k\le2a/5<s\), hence \(k\le a\) and \(k-1\le(s-1)^2\).
Moreover,
\[
Z(\gamma)=as^2-k(a+2s-2)
\ge s(2s-1)(s-1)>2s>\gamma.
\]
Every actual core conormal has dimension at least this parameter-count
lower bound, so the small-subspace extension is nonvacuous at the star
tuple as well as on the expected-rank open.

The geometry theorem itself does not assert all original widths or the
opposite-parity \(\nu=3\) extension. For widths separately shown to have
\(m=s+2q,\ r=aq+k=R_a(m)\), the frozen stacking identity gives the original
critical count, with the expected core \(Z\).

All finite head choices depend on the residual conormal subspaces
determined by the factors already selected. They do not depend on a target
tensor \(T\). Once the tangent map is surjective, a nonzero square minor of
the original tangent matrix is a polynomial of degree at most \(2am^2\)
in the original factors. The finite-grid argument gives one fixed tuple
in \(\operatorname{Fin}(2am^2+1)\), followed by
\[
\forall T\ \exists u,v,w.
\]
Thus the original bounded-factor quantifier order is preserved. There is
no deletion of extra points to reach the critical count; the exact point
count remains a separate necessary arithmetic input.

## 10. Remaining scope

The reviewed source supplies an all-parameter mathematical proof of the
stated \(\nu=1\) detector range, relative to its pinned inputs.
It does not close the unresolved lower-width part of the unbounded
Friedland parent, assert a new \(\nu=3\) theorem, or constitute formal Lean
verification. The source's separate discussion of a possible linear surplus
gain is correctly labeled as an additional unsolved obligation.

