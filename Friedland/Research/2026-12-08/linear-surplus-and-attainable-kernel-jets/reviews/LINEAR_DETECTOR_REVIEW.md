# Independent root review: full linear-surplus detector

2026-12-08 JST. Result: **PASS as a mathematical proof with the frozen
dependencies stated in the note.** This is not a Lean/kernel review.

Reviewed final files:

| Item | SHA-256 |
|---|---|
| `ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md` | `8b800b1d2e90d8be0b6f632a740c5cc59a79c48e545e0ac0066f434bb079c9ef` |
| `ferrers/check_linear_surplus.py` | `f79e31538baa14c52ba91cf5a0d1ebcd530acc30f9b1db1e00b74853878cb336` |
| `ferrers/LINEAR_SURPLUS_CHECKS.json` | `57ba81580127bea4e7c66ce645f10adf071dbf8c4b921b97994915c4a92851ad` |

## Independent mathematical checks

1. For a nonzero output, the projective rank-one fiber closes inside a
   projective linear section whose kernel is a hyperplane. A positive
   dimensional component meets that hyperplane in one lower dimension.
   This proves the bound b+1 for projective fibers, including the empty
   base convention b=-1. Factoring a nonzero rank-one tensor adds exactly
   one scalar dimension; zero outputs obey the same b+2 pair bound.
2. In the rank-r factorization parameter space, both ordered lists have
   full column rank. Fibers over a rank-r tensor are precisely GL_r, of
   dimension r^2. Fixing the first r-1 pairs and bounding the last pair
   therefore proves the asserted codimension on every rank stratum.
   It is not merely a bound on the full linear kernel.
3. Quotienting by an E-dimensional output subspace gives a new Segre base
   of dimension at most b+E by the projective fiber estimate. Transitivity
   of GL(V) times GL(W) on each rank stratum, together with the d-1
   dimensional projectivization of a d-plane, makes d<=c-E a strict
   incidence inequality. The finitely many coordinate-deletion opens
   intersect. This supplies minimum support greater than E.
4. The actual response formula retains the exceptional negative constant.
   For a decomposable input with degree sum at least rho, its top low
   output term cannot cancel: lower sums have lower low output degree,
   and the ordinary high degrees are disjoint. At sum rho-1, its nonzero
   constant cannot cancel. Below this level, a positive-degree right
   factor gives a nonzero top coefficient. A constant right factor leaves
   exactly even left degrees at most rho-2. Thus the claimed Segre base
   is exact over C, not a positivity assumption on complex coefficients.
5. The two GL changes are genuine changes of reserved pure-tail functions
   fixing the star point. They preserve radial rank and the homogeneous
   star relation. On the reserved-reserved sector both actual core-tail
   corrections vanish for a geometric reason, rather than being omitted.
6. The disjoint-node-set construction proves all first-level columns
   independent. Its open intersects the two required U-transversality
   opens with alpha_0 fixed to one. The inherited incidence bounds depend
   on dimensions and transversality, not on the old monomial labeling.
7. At the new cap, 5t<=rho+9. For rho>=47 the inequalities
   3t+13<rho and 7t+25<3rho are strict. These are sufficient for the
   rank-two and rank-one incidence strata. Equality 5gamma=3a leaves
   delta=gamma, which still gives the required delta+1>gamma Borel
   confinement. Ordinary lower projections and the frozen linear stripe
   theorem cover the remaining fixed-plane cases.
8. The transfer is on the full fixed-width conormal and uses the frozen
   proper relative Grassmannian argument. Each subspace may choose its
   own head. The expected-core open and the original grid bridge remain
   applicable. No assertion that one head detects every subspace occurs.

## Replay and corrections

The root independently inspected the literal checker, then replayed its
entire final version. The resulting PASS JSON is byte-identical to the
reviewed hash. It independently recomputes 645 actual responses, exhausts
8,008,850 projective pairs over F7, checks 199,954 cap inequalities, and
builds the three original radial/mixed systems with augmented ranks
152,168,168. The last two include equality at the cap. Finite controls
are not used as an infinite-family proof.

The review corrected one terminology issue before finalization: nu=3 is
the number of free strip variables per slice at the opposite-parity core,
not a width-three head. Both core choices use width-two heads.

No mathematical defect was found in the final note. The remaining
opposite-parity and smaller-width obligations, and absence of a new Lean
verification, are correctly retained.

Final transport audit corrected one carriage-return typesetting character
in the indicator for odd s to a literal LaTeX command. The formula and
all computations are unchanged; the reviewed hash above binds this correction.
