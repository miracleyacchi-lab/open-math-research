# Independent review of the all-odd maximal-reserve detector theorem

2026-12-08 JST. Reviewed `../../boundary/ALL_ODD_BOUNDARY_DETECTORS.md`,
SHA256 `bd3e5bc61cb1ec9699fc7f07a565bc5a79661fe4d4f2ba4e64c676f6bc499d2c`.
Also reviewed the literal checker `../../boundary/verify_literal_boundary.py`,
SHA256 `ac85ea7a85270dde3ef8af1c2400a4e39d4323a1d6162812885da35e37efe099`.
The review is of this theorem and its original-equation connection; it does
not certify the separate core arithmetic, original parent, or Lean geometry.

## Mathematical findings

The symbolic argument is consistent under its stated pinned dependencies.

- For q(T)=T^a+T-1 with odd a, the roots are nonzero and distinct, and
  their squares are distinct. The common-root calculation yields
  T=a/(a-1)>0, contradicting q'(T)=0. The opposite-root identity is -2.
- The elementary symmetric coefficients give A=1 or 1+T^(a-1), and
  B=T^a-1 or -1, according to the parity of s. At a root,
  B+T A=0 in both parities. Thus the claimed two corrected responses
  follow from the pinned exact overflow formula, with no substitution
  into an uncorrected low-degree functional.
- Multiplication by T^3 reduces the response space to independent
  polynomials with monomial degrees s+3 through a-2 and two additional
  polynomials d T^(a-1)-1 and 1-T. Their constant/linear coefficients
  prove independence even if d=0. The additional U2 terms have degrees
  3 and s+1, disjoint from that list. U2 intersect D U2=0 follows from
  the four distinct degrees 0,s-2,1,s-1, since s>=4.
- The rank-stratum estimates in the incidence lemma are sound. For
  rank at most 3, the nonzero diagonal relation polynomial has degree
  at most 4 and hence at most four zero diagonal entries; the total
  projective unknown bound is rho+ell+6. For rank 1, the two diagonal
  relation polynomials each have at most one zero, using distinct
  squares for the second, giving 2ell+3. Rank zero is excluded by the
  two stated intersection properties. The rank-four bound is strictly
  below 4k because gamma>=rho. The numerical inequalities are strict
  for every odd a>=33.
- A rank-(a+rho) augmented minor implies homogeneous rank a, response
  rank rho, and rank X=k because 4(k-1)<a+rho. The two-index ideal uses
  one and the same X annihilating both 1 and T^(s-2); its added origin
  column is precisely T^(a-3). Completion to a rho-dimensional reserve
  is possible because a-k>=rho.
- For the no-overflow ideals, the genuine condition is on projection
  size |J|: s>=|J|+3. The efficient grouping gate 5 gamma<=3a and
  the available reserve dimensions hold for all four residue classes,
  including equality at a=15. This use retains the pinned prior proof
  as a dependency rather than re-proving its entire Borel construction.
- For the smaller bases, the inspected code covers a superset of
  positive overflow coefficients and uses rationally enforceable
  annihilator equations. A modular nonzero minor has the stated
  characteristic-zero lift. I did not replay all 398 reduced finite
  bases; the root agent handles that replay separately.
- Projection to one common fixed-support mixed family is valid after
  transporting the completed first reserve. Only rho detector rows
  are proved when gamma>rho. The manuscript correctly avoids claiming
  a full-gamma stacking formula in those cases.

## Independent original-equation controls

The boundary agent's literal checker solves the divided original radial
equations and then constructs the four actual mixed-head equations. I
checked its coefficients: the multiplier t_j+t_i is exactly the ratio
of the squared-head difference to the ordinary-head difference. Its
free pstar=t_i^3 solution has qstar=1, p_Z3=-t_i, p_Z4=-1, with the
other reserved homogeneous entries and the corner zero. Particular
solutions use pstar=0. Both mixed core-tail correction terms are
present and are evaluated as zero because both reserved covectors
annihilate the actual star marks. This is a justified support vanishing.
The overflow formulas are used only as a comparison after solving the
radial equations, not as an input to the rank calculation.

I separately executed `verify_pure_c_boundary.py` using the unchanged
pinned original-equation engine, Git blob
`924759da2370f5cb7aa7b0f077fff1b12762ffb9`, from commit
`cb275af8a8bc692a29bf5c27ad74dc0edabb6903`. The only edit to its
literal-equation function is its residual-shape assertion, changed
from square to gamma-by-rho. The producer supplies actual factors
and a completed independent first reserve; it supplies no reduced
matrix or response coefficients. Its radial equations are undivided
and its original four mixed equations retain both core-tail terms.

Eight complementary systems passed over GF1000003, without retries:
a=9,15,37,39, each with the pure C-axis of rho cells and with its
two-first-index neighbor. The pure C-axis uses Y power s+2 and all
Z powers 3 through s+1, independently testing the exceptional power-3
assignment. The neighboring ideal uses rho-1 C-projection cells and
the origin on alpha1=T^(s-2). All homogeneous original radial/mixed
ranks equal a^2 and augmented ranks equal a^2+rho. The residual
shapes are respectively 3x3,9x6,19x17,21x18 in the four dimensions,
which directly checks gamma need not equal rho.

Output `PURE_C_BOUNDARY_LITERAL_CHECKS.json`, SHA256
`5d769c01fae9ab47417bc89a9660eb2e6bfef0e788c914546722e1590899df81`.
Script SHA256
`3b66cfe61311b0d820690a89c291b9fe428e816aa2fa69bf17e06c3f5986c99d`.

These computations are independent finite controls of the original
equations. They are not extrapolated to prove the infinite range;
that range rests on the projective incidence proof and pinned
no-overflow construction. No original-parent completion or geometric
Lean verification is asserted.
