# Exact schedule after the checked D8 consumers

UnitUpperMulVec1828 proves injectivity of R from the diagonal ones and
all cells below the diagonal of U*R. The key is an arbitrary Nat-valued
function, with the hypothesis on every ordered pair whose column key is
at most its row key (ties require zero off-diagonal). Its proof selects a
maximal key in the nonzero support of x−y. It does not require a field,
a determinant calculation, square R, or strict-upper entries.

D8UpperActualConsumers1828 instantiates this on the original small
and large donorReduced1522, using exactly the already accepted physical
hL and hPi and key(t,k)=8*t.val+k.val. Their conclusions are injectivity
of the original galeReduced1422 L H; the global lower-cell input remains
an assumption, not a completed injectivity or GridSpan proof.

Exactly necessary at global row i: all columns 0..i. With 8-column
marks, checking marks 0..floor(i/8) covers this. A block must not straddle
an 8-row boundary when seeking the exact rounded schedule. For small,
prior 33 full rows cover 561 necessary cells and 680 needed rounded
cells. Total targets are 4,656 exact or 4,992 rounded; before the new
prefix the remaining counts are 4,095 exact or 4,312 rounded. Big prior
panel0 rows 0..45 cover 340 exact or 368 rounded; row0's 24 off-panel
cells are upper only. Big totals 77,028 exact or 78,400 rounded. At this
starting point the remaining targets are 76,688 exact or 78,032 rounded.
These are counts of proof obligations, not claims of checked capacities.

## Canonical inverse source (no per-panel freedom)

Only big physical panel0 exists so far. Canonical U values use the
**same frozen inverse candidate**, with named Lean definitions by row
cohort. For a future panel, import these weights, do not regenerate a
second literal. For small use ONE leftRow within its single rounded-prefix
module, shared across every required mark of that row. For the global
matrix U, assemble from these named pieces by global lexicographic key;
every panel proof must reference that same piece or supply a checked row
equality. A general equality for independently chosen panel weights is
not sufficient. A file/hash alone does not prove an equality of terms.

Big row cohorts:
- Row0 uses R0M0.leftRow from D8LargeFoldR0M0To21624. Only col0 is needed.
- Rows1–3 use Panel.uu from D8LargePanelData1624 (actual readback from
  D8LargePanelActual1624).
- Ordinary B row cohorts R4To8, R8To12, and from R14To18 onward have each
  their single canonical public Panel.RaTob.weight.
- Rows12–13 use Panel.Central1732.U; the checked complement also uses
  this exact U, definitionally (no duplicate tape).
- No second big physical panel or final piecewise global U is claimed
  checked here. Prior physical panel readback actual_D8_large_panel_readback1624
  stays frozen and is imported by the exact ordinary B output proofs.

For small subsequent proof files the prefix generator keeps only
the quotient digits for the needed marks and declares the exact
d8_inverse_required_rows…_1828 theorem; its condition uses the global
key and its sole leftRow source. Neither above-diagonal small cells
from the prior full rows nor the optional extra checked columns inside
a rounded mark need revalidation.
