# Exact generic contact gate, paper side

Assume the strict rectangular H3 setup, c>L and hypothetical defect of the
maximal actual Jacobian rank d<abc. Put r=R, U the raw arm-coefficient space,
and H_i the raw two-arm pair space. Let Rad(K^r) be the span of marked
radials. Two elementary marks-only tests are the rank r of Rad and rank
r+L of the matrix adjoining H_i to Rad. For a fixed i, use its two mark
factors at coordinate 1 in each factor and all other r−1 radials in distinct
coordinate pairs outside its first row and column. This fits because
r−1≤(a−1)(b−1); it has independent radials, raw H_i dimension L+1, and
their intersection is exactly the i-th radial. Thus for each i these
polynomial rank lower bounds have witnesses. The common maxima lemma
propagates these lower-rank tests also to actual max-Jacobian pairs, jointly.
Equivalently, first use a nonzero minor of the max-Jacobian witness and
nonzero minors of the marks-only witnesses: each polynomial on the
underlying affine space is nonzero, so their product is nonzero on it.
Radial independence forces both marked factors to be nonzero. Therefore
the tangent contributes at most L+1 prequotient and its radial is lost,
so the quotient tangent dimension is exactly L.

Now d+2r < r(a+b+c), as d<abc≤r(L+c). The strict guarded proof
actual_genuine_nonradial_relation140 produces a true raw relation
Jᵀu=0 with a nonzero projective pair component at some label; it removes
only the two literal coordinate-rescaling directions per mark. Permuting
marks witnesses the same property at every chosen label separately
while preserving calibrated maximal Jacobian rank and radial independence.
For fixed i, the checked theorem actual_nonradial_stack_rank140 says that
the witness's existence is exactly a strict lower bound on stacked rank:
r+d < rank((u,k) ↦ (Jᵀu, pair_i(u)+Rad(k))).
This matrix has polynomial entries in actual marks, so selecting a witness
minor makes this an ordinary lower-open test. Combine the finitely many
tests on the same maximal rank actual base along with radial/tangent
tests. This generic issue does not require a simultaneous choice of
individual tangent relations for different labels; it requires a single
configuration at which each label has its own true relation.

For hMark and hSupp, one must also carry a common conormal. The two-ended
adjugate-polynomial join in COMMON_MAXIMA_NOTE gives exactly this: on the
single actual maximal-Jacobian locus, combine the preceding marks-only
tests with individually witnessed global maximal support rank and each
global maximal stopped-test rank. The resulting single configuration
satisfies every rank hypothesis in the checked modules. All strict
inequalities used to obtain witnesses are relative to the common d and r.
Here there is no independent choice of auxiliary supports or contact planes.
stopped_gate_of_actual_stack140 then gives dim ker(L_iT)≥2 for every i,
from c>L and the genuine local witness. In particular c=L+1 is included.
This establishes the initial actual contact/coflag inputs mathematically
on the defect locus. It does not establish PROJECTIVE_RECORD's higher
projective-record fixed-fibre density, higher moving rank bound, or branch
arithmetic.
