# 1444 odd-wide G9 integrated original path

Caveat: acceptance is recorded only in ACCEPTANCE-1444.tsv. Raw candidate code is not a verified theorem or official cut.

GridSpan target `RectangularH3.ThirdG9.g9_odd_wide_grid1444` has exactly the wide normal branch conditions: `R=u+(t-q)+v*t`, `c=u+1+v`, `6≤t`, `1≤q≤t-2`, `(L-t+1)/2≤v`, `2*t+1≤a≤b`, `t≤R`, `L+2=a+b`, `4*t≤L`, `R+t*(L-t+1)=a*b`, `a*b*c≤R*(L+c)`, odd `(t-1)*(L-t)`, even `u`, and `2≤u/2`. It does not claim the odd-u final mixed or lone-pair branch.

- Use one actual special slot (source `g9_native_wide_special_raw_open1057`), not a second independent allocation. `g9_odd_paid_trace1444` runs the original odd packing on that slot's exact donor payments.
- `g9_odd_joint_masks1444` uses the proved disjointness of paid centers and the two-size stock, so adding Step A singleton targets does not change Step B's literal shared bridge or paid halves.
- `g9_odd_pair_receivers1444` proves exact two-label row sets; `g9_odd_final_receivers1444` proves special/full rows singleton when u is even. `g9_special_in_odd_bin1444` preserves original column coordinates under literal inclusion, with the same target and weight labels.
- Each ordinary pair uses the accepted original native `g9_odd_native_pair_local1352` with both retained ranks already proved. Full owner uses the accepted `g9_full_owner_native_bin_hlocal0922`. All use one explicit allocation; separate raw local witnesses are intentionally combined only by the existing global original-raw consumer, not identified with one another.
- The global consumer `g9_grid_of_literal_original_locals0857` enforces simultaneous raw nonzero conditions and original weighted-tangent readback. Index each bin by a representative receiver in `Fin c` (duplicates harmless) instead of assuming every numeric bin is nonempty.

No independent verification launched outside the root dispatcher. Official residual equivalence and target-valid cut are separate from GridSpan acceptance.

## Final accepted boundary (1444)

Both the genuine geometric conclusion and its light wrapper passed strict, independent kernel and standard-three-axiom audit:

- `RectangularH3.ThirdG9.g9_odd_wide_grid1444`, with the parameter conditions above and no further witness premise: `GridSpan a b c R`. Strict 7.204s / 3,316,224KiB; K 9.659s / 2,815,884KiB; named audit 3.766s. Source 6f68d79041fccccb81679dc1edf6f2f235b28563a4a08f0c165834c844d5e7d2; object 07e649d4fa84643054a5c64747232e24accc48cb02238b52a262c5c74282f978.
- `RectangularH3.Backwards107.valid_third_g9_odd_wide1444 : ∀ {a b c}, Strict a b c → thirdG9OddWideHit1444 a b c → GridSpan a b c (expected a b c)`. Strict 3.155s / 2,756,532KiB; K 8.684s / 2,425,108KiB; named audit 3.014s. Source 2954c23d46da397a7c5f02e0bcb0fb1e00e0fb2d34902a059ed4271bd9b462ed; object 2714b3c51fec15a8e0a5b1f36c5d35006167b4ac9439f181807c3a199e9d2d9c. Uses the accepted tiny Coverage boundary in h3-link-1300/coverage-thin, no P37 scope bridge.

All six receipts hash-check. There is **no new official cut** in this lane. Exact P37 overlap with older cuts was not verified. The previously checked even-wide branch is disjoint in the explicit demand parity parameter; that observation is not a statement that all of the new region survives current Scope. The representative arithmetic candidate (13,130,151;874) fits the new branch with u=6, q=2, v=144, t=6, L=141 and D=675, but is not asserted live in P37. Remaining named G9 obligations include the narrow/nonwide cases, lone pair and odd u trailing/mixed masks, and the exact P37 import/relink and new official consumption.
