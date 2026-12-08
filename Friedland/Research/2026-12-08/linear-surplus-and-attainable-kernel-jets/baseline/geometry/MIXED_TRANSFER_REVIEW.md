# Independent audit of the universal actual-pair transfer

2026-12-08 JST. The reviewer worked independently on the larger-surplus
geometry branch and inspected the mixed continuation's displayed proofs,
the frozen actual-map definitions, the raw matrix implementation, and the
coordinate negative control.

## 1. Exact reviewed versions and conclusion

| Artifact | SHA-256 |
|---|---|
| `round3/mixed/UNIVERSAL_PAIR_TRANSFER.md` | `0b11b093fa390e4e8095707b61fa7a4cf6020a4695a8b5dadaa7ac8cd91cc5bb` |
| `round3/mixed/verify_universal_pair.py` | `4b648cd8f74f66788293ecd4473920fcf2ae6e5c94942de15c59f7bdc94123a9` |
| `round3/mixed/UNIVERSAL_PAIR_CHECKS.json` | `b5b5d676a73405747f036fe0aac17c529728a2aa8265bcd6792829c87dcee8c1` |

**Conclusion: the revised Theorems 1–3 and the stated deformation
consequences pass this mathematical audit under their displayed hypotheses.**
The coordinate corollary must retain its revised restriction to active
groups. No general actual-factor witness or new original Friedland format
is inferred from these criteria.

The initial proof version with SHA-256
`ec96140c8bfc40d4a698d4f340506a9b7e54f9e1c9300a33f5551d0a2216fd03`
overstated the coordinate corollary by referring to the whole special sum
without excluding inactive groups. This review identified that issue. The
reviewed revision explicitly corrects it and adds an actual-coordinate
negative control. The correction affects the scope of that corollary, not
the coefficient criterion, raw-matrix openness, or Theorem 3's active-group
classification.

## 2. The coefficient map tests every subspace of dimension at most d

For \(P(\lambda)=P_0+\lambda P_1:W\to Q\), the displayed map \(T_d\)
is exactly the coefficient map for

\[
P(\lambda)\sum_{i=0}^{d-1}\lambda^iv_i.
\]

The first and last coefficients are \(P_0v_0\) and \(P_1v_{d-1}\),
and the intermediate coefficients have the stated adjacent-block order.
Therefore its kernel is exactly the polynomial kernel of degree at most
\(d-1\), with no assumption \(\dim W=d\).

If a nonzero polynomial kernel exists, its coefficient span \(S\) has
dimension at most \(d\). The restriction to \(S\) has a nonzero kernel
over \(\mathbb C(\lambda)\), so all its full minors vanish identically.
This last step is essential: even if the particular polynomial vector
vanishes at a numerical root, the restriction still fails injectivity
there. The proof does not mistake a vanished chosen vector for a kernel
test at that root.

Conversely, if a fixed \(s\)-plane, \(s\le d\), is never detected, its
normal pencil rank is \(r<s\). For \(r>0\), choose an invertible
\(r\)-minor and one further column. Signed \(r\)-minors give a nonzero
polynomial relation of degree at most \(r\le d-1\); the relation holds
on every row by the normal-rank condition. For \(r=0\), a nonzero
constant kernel vector suffices. This proves the converse without
assuming that the entire \(W\) is small enough to be injected.

Testing only \(d\)-planes is equivalent when \(\dim W\ge d\), by
extension of smaller subspaces. Allowing the full projective first-component
line adds no missing case: a nonzero homogeneous minor cannot be supported
only at the point at infinity. The zero source is harmless, since its
coefficient map and all its restrictions are injective.

The necessary size inequality \(d\dim W\le(d+1)\dim Q\) and its excess
form \(e\le s+1+\lfloor s/d\rfloor\) were independently recalculated.
The shift pencil in the proof has minimal nonzero polynomial-kernel degree
exactly \(d\), so it correctly demonstrates sharpness for abstract
pencils. The note correctly avoids claiming that this abstract example is
realized by the original tensor constraints.

## 3. Raw J and the moving receiver quotient

The raw map \(\mathcal J_d\) first imposes every equation
\(C_\mu v_i=0\). Its remaining blocks are precisely the coefficient
blocks of \(M_0+\lambda M_1\), each minus a separate actual receiver
column \(R_\mu u_i\). All repeated matrices retain the same actual
entries.

At any fixed tuple, project those blocks to
\(Q_\mu=H/\operatorname{im}R_\mu\). This identifies the projected
conditions with the coefficient map on \(W_\mu=\ker C_\mu\). More
generally, even before assuming receiver injectivity, there is an exact
sequence of vector spaces

\[
0\longrightarrow(\ker R_\mu)^{\oplus(d+1)}
\longrightarrow\ker\mathcal J_{d,\mu}
\longrightarrow\ker T_{d,\mu}\longrightarrow0.
\]

Surjectivity on the right holds because each projected zero coefficient
lies in \(\operatorname{im}R_\mu\) and hence has a lift. When \(R_\mu\)
is injective, every lift is unique. Thus raw injectivity is equivalent to
receiver injectivity and the universal pair condition, as stated.

The full column rank of this fixed-size regular matrix is open. No basis
of the potentially jumping pair kernel is chosen, and no fixed unrelated
receiver plane is substituted for the actual columns of \(R_\mu\).
The first-only mixed equations ensure that the projected ambient
contraction extensions restrict to the intrinsic contraction maps on
\(W_\mu\).

The separate constant-rank chart for the other groups is a real hypothesis:
it provides their fixed regular source coordinates. The source explicitly
retains that hypothesis and does not claim that several excess local
kernels are automatically handled by the one-pair raw matrix. Once a
special actual \(\mathcal J_d\)-witness exists and the desired local rank
open is nonempty on the same irreducible parameter space, their opens
intersect. This is a valid sufficient transfer, not a construction of the
missing witness.

The simultaneous product-of-Grassmannians version correctly replaces the
single-pair criterion when several groups may have excess source dimension.
The source uses every dimension tuple \(0\le s_G\le d_G\), so empty
top-dimensional fibers do not make the lower-dimensional requirements
silently vacuous.

## 4. Coordinate necessity and sufficiency

At a coordinate long-factor tuple, every own long-arm equation restricts
the first-factor covector in one coordinate cell, and first-only equations
kill whole marked cells. Thus the local kernel is the asserted direct
sum of coefficient spaces; there is no coupling between distinct cells.

For the mixed pair \((e_p,f_q)\), each surviving cell in row \(p\) or
column \(q\) has its own one-dimensional target coordinate. Every off-star
cell is invisible for all actual mixed first components. These facts
establish all three obstructions in Theorem 3:

- A nonzero off-star source line is never detected.
- Two active groups occupying the same star cell map two chosen lines
  into one target line.
- An active group with desired dimension at least two cannot have a
  two-dimensional coefficient space in a single target cell.

Conversely, when the three conditions hold, a group with \(d_G\ge2\)
has at most one source line in each of its nonzero cells. A single actual
first component avoiding finitely many annihilator hyperplanes detects
its entire special kernel. A group with \(d_G=1\) only needs to detect
its chosen source line, and one nonzero cell coefficient gives a proper
hyperplane to avoid. Distinct active groups have disjoint target cell
supports. Their first components vary independently as actual components
of the same mixed vector. This proves sufficiency without replacing
actual first components by arbitrary linear maps.

## 5. Why the inactive-group correction is necessary

If \(d_G=0\), every tested subspace in that group is zero. The universal
property therefore imposes no condition on the special \(W_G\), even
if it is nonzero. Thus the corollary can force injection of the entire
special **active** sum, but not of every special local kernel. Generic
vanishing of an inactive kernel does not imply its vanishing at the
special tuple. The revised statement and its 4+3+2 discussion now preserve
this distinction.

The revised negative control was checked independently. It uses \(m=4\),
six common marked pairs, an active pair with three own points, and an
inactive singleton with two coincident own long pairs. Its desired generic
dimensions are

\[
\delta_{\mathrm{pair}}=2(16-6)-6\cdot3=2,
\qquad
\delta_{\mathrm{singleton}}=[(4-2)^2-4]_+=0.
\]

At the coordinate tuple the pair has six one-dimensional star-cell
coefficient spaces. The actual mixed component \((1,2)\) detects all six.
The singleton has a six-dimensional special kernel, including off-star
cells. Therefore universal detection of every active two-plane holds,
while the full special source has dimension twelve and target dimension
six. This is an actual-factor counterexample to the unqualified old
corollary and confirms that the corrected scope is necessary.

The stress-family arithmetic also checks: for even \(m\ge70\),
\(d=m+22\), \(q=2m-48\), and \(s=q-d=m-70\), one has
\(\lfloor q/d\rfloor=1\) and \(\lfloor s/d\rfloor=0\).
The possible special pair source dimension is at most \(q+1=2m-47\).
This is a necessary size filter; it supplies no general joint-rank proof.

## 6. Independent implementation replay and scope

The reviewer imported the revised verifier without executing its file-writing
entry point and replayed, modulo 1009, its five sharp abstract controls,
ten literal coordinate controls, and the inactive-group negative control.
They passed. The result is in `MIXED_REVIEW_REPLAY.json`; no mixed-source
file was changed by the review. The source's own checks also record both
primes 101 and 1009.

These bounded calculations verify ordering and concrete examples. The
all-dimensional conclusions reviewed above rest on the displayed algebraic
proofs. The general shared-factor witness, the full Friedland conjecture,
and acceptance of any external formal-proof submission remain separate
unproved or unverified matters.
