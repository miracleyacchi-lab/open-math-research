# Independent review of the remaining actual mixed map

2026-12-08. Reviewer: `/root/uniform_proof`.

Reviewed read-only:
`../residue_pooling_continuation/REMAINING_ACTUAL_MIXED_MAP.md`,
SHA256 `0d0a77146584a3dfdffb6c6eae69becc4232292a485136b27e5524d0d764afc1`.
No source mutation, new parameter tests, or Lean verification was performed.

**Verdict: the kernel identity, dimension implications, and stated open
obligation are mathematically correct.**

1. The first-arm equations split over `A=⊕A_i`, while a pure label's
   two long arms are supported in its own first-factor summand. Thus
   the annihilator before the mixed long arms is exactly `⊕K_i`.
   This equality does not need `dim W=r`. At a mixed label, evaluating
   the first output on `y_l`, or the second on `z_l`, is zero by the
   already imposed first-arm equations. Hence the target really is
   `y_l^perp⊕z_l^perp`, of dimension `2m−2` for nonzero long factors.
   Every remaining original tangent arm appears once in the displayed
   evaluation map. Its kernel is therefore exactly the original full
   conormal, not an abstract replacement for it.

2. The universal lower bound on `dim K_i` follows by counting `r`
   first arms and `n_i` pairs of pure long arms. Dependence among
   the actual products can only increase the conormal. The local
   interpolation formula makes this bound exact on a generic common
   nonempty open when its specified count/range hypotheses hold.
   The source explicitly keeps a lower bound at other counts and
   later phrases the equality conditionally. In particular, it does
   not assert exact interpolation for every smaller `n_i`.
   The companion critical-range lemma concerns the floor and ceiling
   of `d_i H/L` under its stated original critical hypotheses; it is
   not a range statement for arbitrary decompositions and budgets.

3. The arithmetic identity follows term by term from
   `[v]_+−[−v]_+=v`:
   `delta−O=aH−L(r−k)=kL−sigma`. If the actual mixed map is injective,
   then `delta<=dim K<=kL`, proving the necessary condition
   `O<=sigma` independently of local maximal-rank assumptions.
   At perfect budget, `Lr=aH` makes
   `floor(d_i r/a)=floor(d_i H/L)`, so `O=0` and
   `delta=Lk_0`. The claim that the actual remaining map is square
   still correctly assumes the local equalities. No implication from
   equal dimensions to a nonzero determinant is made.

4. The mixed first components do not enter `K_i`: the first-arm
   conditions use every vector of `A_i`, and the only long-arm
   conditions in `K_i` belong to pure labels. They can therefore
   vary after fixing these spaces. Their maps remain coupled through
   the same actual long factors, so generic linear-map independence
   cannot be substituted. One admissible injective mixed map would
   imply a full original Jacobian at that tuple by the kernel identity,
   and hence a nonzero polynomial full minor of the original Jacobian.
   The note correctly leaves the existence of such a tuple unproved.

Reading convention retained throughout: local equality is a generic
statement on the appropriate actual-factor open, not a pointwise identity
at every specialization. The exact kernel and obstruction identities are
pointwise under the stated nonzero-vector conventions. The distinction
between these two kinds of assertion is essential and is respected by
the final mixed-map conclusion.
