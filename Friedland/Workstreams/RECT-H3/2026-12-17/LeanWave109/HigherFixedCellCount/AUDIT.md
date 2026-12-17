# HIGHER §1 / PROJECTIVE_COVER: exact Lean boundary after actual tangent readout

## Pinned sources reviewed

Repository: miracleyacchi-lab/open-math-research. All source paths below
are relative to `Friedland/Workstreams/RECT-H3`; source retrieval at
`53cb39adbdab13938d59043c48fdb7ce2bc1578b`.

| Paper source | Git blob |
|---|---|
| `2026-12-16/all-first-axes-from-25/PROJECTIVE_RECORD.md` | `292c18ff2539a6476984906e4167914aa990cbb1` |
| `2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md` | `ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba` |
| `2026-12-16/five-rows-and-third-width/HIGHER.md` | `9890c05652b4bcc9e78cf9b9b0622a3c0901d` |
| `2026-12-16/all-first-axes-from-25/PROJECTIVE_COVER.md` | `08679315041ef2f1b7089d9122a22b9950f6e3c8` |

## Strictly proved input and fixed-flag charge

The Wave108 endpoints `projective_record_after_radials_of_P`,
`projective_record_after_radials_of_cuts`, and
`descended_actual_tangent_record` give polynomial density of the joint
record realized by a true radial quotient and readouts of all selected
two-factor tangents from it. The gauge does not separate mandatory
cross cells.

For the fixed-flag part of FOLDED_CROSSES §3, choose the row label of a
cell on a marked row, and otherwise its selected-column label. This is
a literal primary owner: its marked tangent contains that cell, as a
coordinate column of the tangent readout. The number of retained cells
is exactly k(b+(a-k)-1)=k(L-k+1); removed are precisely the k selected
radials. This counts each shared cell only once. If the actual pair
annihilators contain fixed g-planes F_h, then each retained cell is
annihilated by the plane for its primary owner. Evaluation onto F_h^*
is surjective by finite-dimensional biduality and extension/restriction
along the inclusion F_h into the dual. Cellwise evaluation maps form
one surjection because the ambient space is the space of all joint
records, with one vector per physical cell. Consequently the enlarged
linear incidence for these fixed planes has codimension k(L-k+1)g.
The true incidence is contained in this kernel; keeping the second
owner's constraints at a cross can only make it smaller. This is the
large-branch fixed-plane cost in FOLDED_CROSSES, not the dimension of
the set of *varying* flags over a general record. In the large branch
their remaining parameter charges are p_Z(E-p_Z) for Z and at most
k*g*(p_Z-g) for the internal planes. Thus the fixed cost, after the
internal planes are counted using g+w=p_Z, leaves exactly the paper's
k(L-w-k+1)g loss; the flag chart and motion arguments are still needed.

## Smallest missing connection

The closest checked geometric pieces already exist:
- `LeanWave89/PaperActualFlagFamily89.lean:actual_flag_family89` gives
  simultaneous pivot graph coordinates to included planes in a
  *given* flag; `LeanWave90/PaperActualJointFlag90.lean` provides
  pointwise record coverage once all cell equations are linked to
  that flag.
- `LeanWave95Bridge/PaperGalePhysicalMotion95.lean:actual_gale_chart_quotient_rank95`
  computes the rank of the projected velocity for P on fixed pair
  tangents under its stated maximum-rank/support hypotheses.
  `LeanWave94/PaperGaleSelectedDensity94.lean:actual_gale_selected_density94`
  promotes surjective selected P velocities to density over that one
  fixed pair configuration. It does not retain a corresponding Z
  or a simultaneously valid defect flag.
- `LeanWave88/PaperFibreChartBound88.lean:finite_fibre_chart_bound88`
  counts finite rational charts assuming `hU` (dense record base),
  `hF` (dense selected physical coordinates in an actual fibre for
  every base point), and `charts` (these points are covered by the
  indicated physical charts). The existing six-marker terminal
  specializes its count and retains those hypotheses as inputs.

The next missing theorem is the joint generic-defect *realization*
supplying `hU`, `hF`, and the flag charts for the **same** actual
tangent family and general k. In particular, the unrestricted genuine
record density proved in Wave108 is not the requisite density of
records of actual flags on the chosen generic-defect open. At a fixed
generic pair configuration, the actual supporting-plane arcs must
remain in the locus where the very same contact data define Z and
F_h=Z∩K_h with their fixed dimensions and incidences. The conclusion
must cover varying chosen pivots using finitely many chart choices;
one fixed pivot over the entire base is not required.

A compact route avoids formalizing a submersive forgetful map from
(P,Z) onto P: retain q=nu+rw-cp independent physical coordinates of
P as fibre outputs and charge the flag graph p(p_Z-p) extra source
parameters, while imposing P⊂Z (already a pointwise chart). Then the
support branch identity (c-p)(p_Z-p)=0 gives the same net movement
q-p(p_Z-p)=nu+rw-cp_Z; q need not be rounded against zero because the
independent record count separately bounds the source. This is the
same budget as HIGHER §1, not an assertion that P=Z at full support.
The retained P arc and the existential Z must be produced together from
the actual generic-defect realization, not just separate dominance
theorems. A possible certificate is an explicit nonzero guard made of
pivots in the ranks defining the contact J_h, their summed S, and Z.
After rational Gaussian elimination in that one chart, actual support
arcs through a point satisfying the guard can carry the same
rationally reconstructed flag. The guard must be proved nonzero on
a pair/configuration chart whose joint record base remains dense.

For the small-contact branch, one also needs simultaneous independence
of the chosen pre-quotient contact lifts (FOLDED_CROSSES §3), to use the
stronger k(L-w)g loss. The large-branch primary-cell count does not
supply this assertion. Once HIGHER (1) and its stated scalar inputs are
proved, PROJECTIVE_COVER §§2–3 still requires its rational cover to be
checked and combined with the width exits; then the existing literal
tangent/minor-to-GridSpan bridge can be used. No GridSpan or entire
PaperInputs item is claimed here.
