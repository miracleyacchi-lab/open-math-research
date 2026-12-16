# Rectangular H3 Lean verification, Wave 17

**Status:** verified increments of the strict H3 target, not the complete Lean theorem or an official checker submission. No existing Lean source has been replaced.

| Track | Verified increment | Remaining in this track |
| --- | --- | --- |
| Initial four-row strip | `A4MixedCover` proves `four_initial`, the literal grid result for all strict (4,b,c) with c ≤ b+4. No congruence condition on b. | Four-row instances beyond this and previously verified regions. |
| Short eight and nine | A new checked grid witness for (8,29,31), and `eight_two_to_six` at arbitrary width. Exactly (8,32,33) and (8,33,34) remain on the checked eight-row short list. New terminal grid witnesses for (9,15,16), (9,15,17); `short9_through_15` covers the strict short side at width ≤15. | Other nine-row and short-branch obligations. |
| Middle lower atlas | Two checked geometric families, Mono and Flex, close 82 + 65 new entries. Their literal-grid theorems use explicitly defined key lists. Census: 26,058/26,430 through named routes, with 372 outside those routes. | The census is not an additional theorem for the outside keys. |
| Shared geometry | Actual diagonal slot rank, disjointization, and a grid construction under a precise overlap/tail witness; a literal common projective chart assembles separately full-rank output blocks for its *exact* local matrices. | Existence hypotheses for general owner configurations; connecting the paper's projective rank witnesses to those exact matrices and proving the remaining incidence. |
| Large first axis | Graded limit/incidence reduction, maximal-basis row scaling, and the mixed-data bridge. | Bounded chart, owner-limit passage, outside incidence and original defect/interval discharge. No unconditional large-first theorem yet. |

`Integration/Wave17WideFinal.lean` proves the exact residual equivalence after the all-width four-row initial strip and the new middle routes; it does not prove the residual. Eight-row and nine-row modules are separate so changing a finite witness does not trigger rechecking the wide atlas.

The additional (7,39,40) checks prove actual component blocks, not whole-format grid spanning. Status and replay instructions accompany the certificate bundles. An input source with no successful checked terminal receipt is preserved as work in progress, not counted. See the corresponding `Friedland/LeanArchive/2026-12-16/Wave17` manifest for all archived sources and receipts.
