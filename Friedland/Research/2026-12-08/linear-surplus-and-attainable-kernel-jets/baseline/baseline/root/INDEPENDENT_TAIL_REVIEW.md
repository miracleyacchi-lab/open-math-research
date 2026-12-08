# Independent root review of exact critical counts and the final tail

2026-12-08 JST. Reviewed final sources:

| File | SHA256 |
|---|---|
| `bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` | `7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310` |
| `bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md` | `5a05b62b4585bb728d43ea3e2e53a926a70176f0a14455073102a1aab5f8db61` |

The root read both proofs in full, independently expanded the core/slack
identities, checked the parity table, and compared the width-one criterion
with its pinned original proof, Git blob
`90486327b5579ad4a636ad67c55373fa6623e8bb`.

For h=(a-2+nu)/2 and gamma=4k-a nu, direct expansion gives
`4Z=a(a-2)^2-gamma(2a+nu-4)` and
`gamma q-Z=(aq+k)(a+2m-2)-am^2`. Thus the critical surplus is the least
integer in its congruence class **at least** `a(a-2)^2/(a+2m-2)`.
Non-strict comparison at equality is essential. The subsequent carry
argument uses this correct comparison, so no perfect case is lost.

The old caps exist in both parities for every odd a>=13. The new nu1 caps
cover every lower congruent surplus for a>=49: exactly one intermediate
case, gamma=s-2 when s=3 mod4, requires the separate one-overflow theorem.
There are no other skipped remainder levels. Expected core rank is available
at every one of these levels, and Z>gamma; the full relative-Grassmannian
theorem also explicitly handles smaller residual subspaces.

For the final consecutive tail, G*=G3+2 is chosen intentionally, not replaced
by the larger maximal nu1 cap. The larger cap alone would leave some
opposite-parity targets untreated. At a target whose surplus exceeds G3,
the critical increment must be s+1 and the source surplus must equal G*.
The exact width-one criterion then has excess `2q+2k-s^2>0`.
The required source span and border rank are nonempty opens in the same
actual-factor space. They intersect before gluing.

The ceiling endpoint is exact: at q=ceil(Z/G), slack is in [0,G-1], smaller
than the tangent denominator. The construction therefore starts at the
critical count, not one above it. At later widths the proof changes k with
the actual critical remainder. The final four-argument notation
`Spans(a,m,m,R_a(m))` agrees with the pinned predicate.

The real threshold is `T(G)=a(a-2)^2/(2G)-(a-2)/2`; rounding to the required
parity adds less than two. Since G*>=(a-9)/2, the exact rational expansion
is `a^2+9a/2+52+441/(a-9)` after this rounding bound. For a>=49 this is
strictly less than `a^2+9a/2+64`. Hence the stated uniform both-parity
bound follows, while the exact M* formula gives the sharper displayed
examples. The one-parity maximal-cap expansions were independently checked.

No unresolved issue was found in these final written proofs. This review
does not establish the unhandled smaller widths or a formal Lean theorem.
