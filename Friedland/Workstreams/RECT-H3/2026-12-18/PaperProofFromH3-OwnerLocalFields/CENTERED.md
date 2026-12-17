# CENTERED on b79ecd40: exact remaining interface

The shortest existing Lean endpoint for the paper's paired branch is
\(\texttt{RectangularH3.Centered.Bank.PairBook.grid_of_paired_counts}\)
in CenteredPairedCounts151. Its inputs are one physical Round, a Bank and PairBook per receiver, the paired capacities and the delivered count. It proves GridSpan with the correct witness order. CenteredRoute125's grid_of_finite_plans is strictly earlier: it requires explicit plans. CenteredTightFinal146 closes one full format, \((25,25,89)\), using a more specific erased receipt. Do not mistake that receipt or the finite number of Python successes for all-format Lean evidence.

There is no unsupplied rank hypothesis in 151: its dependency chain goes through paired slot assignment, vacancy completion with real unreserved labels, actual normalized directions, one common configuration, and interpolation. What remains on the negative nonquadratic paired portion is the universal *construction* of Round/Banks and passing packet masks/slot capacities from every format. The canonical and quadratic Hall portions have separate proof routes. The archived paper finite verifier supplies this construction algorithmically and checks its guards; it is not the same as a Lean theorem proving the arithmetic checker exhaustive and transporting its acceptance to the structure inputs.

## Two inexpensive reductions for a compressed checker

Let \(S_i=M_i d_i\), \(X_g=K_g e_g-N_g\), \(\sigma=\sum_i S_i-\sum_g X_g\), and \(s_g=\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor\). Write the cyclic primitive as
\[
 U_i-U_{i-1}=S_i-X_{i+2}-s_{i+2}.
\]
The increments sum to zero. One common integer shift makes all \(y_i=U_i+\lambda\) lie in \([0,S_i]\) if and only if
\[
 -\min_i U_i\le \min_i(S_i-U_i).
\]
The centered midpoint is the floor of the average of precisely those bounds, so it succeeds whenever this single interval is nonempty. Once a mask gives total secondary deliveries \(y_i\), the demand inequality needs no separate receiver computation:
\[
 D_{i+2}=S_i-y_i+y_{i-1}=X_{i+2}+s_{i+2}\ge X_{i+2}.
\]
Indeed \(s_g\ge0\) by \(\sigma\ge0\). Existing CenteredBudget149 then accounts for the ordinary row count and vacancy budget; this identity supplies its inequality without constructing any filler labels.

For one receiver, pad each of the two positive load lists of lengths at most \(e\) to \(e\) entries using zeros. Opposite placements with slot sum at most \(K\) exist if and only if
\[
 \#\{A\ge t\}+\#\{B\ge K+1-t\}\le e \quad(0\le t\le K+1).   \tag{H}
\]
Both endpoint tests are needed: they forbid an entry \(>K\) in either list. Necessity follows by disjointness of the corresponding slot sets. For sufficiency order \(A\) weakly increasing and \(B\) weakly decreasing. If at index \(j\) (one based) their sum exceeds \(K\), take \(t=A_j\). By the endpoint guards \(1\le t\le K\) for this violation. Then at least \(e-j+1\) entries of \(A\) are \(\ge t\), and at least \(j\) entries of \(B\) are \(\ge K+1-t\), contradicting (H). This handles ties and avoids certifying permutations as numeric data: witnesses for the existing PairBook.opposite can be selected abstractly by sorting, and (H) proves their cap. The two counts at each level can be obtained by one pass over the mask's true per-label load histograms and one backwards cumulative sum per histogram.

These two proofs isolate the residual scalar input: each assembled packet mask must have the checked token shapes and total \(y_i\), and the joint threshold counts (H) must pass. Do not replace this with aggregate load totals, or assume the masks exist merely because the midpoint interval is nonempty. A Lean implementation can derive capacity/demand symbolically, check only the histogram/decoder and bounded domain slices in small Nat-only modules, then feed 151. This memo supplies reductions and the exact existing verified endpoint, not a universal certificate replay or new executable Lean.
