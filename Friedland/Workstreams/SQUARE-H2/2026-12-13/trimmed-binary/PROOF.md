# Removing forced coordinates before binary elimination

[Previous reduction](../geometric-mask/PROOF.md) · [Tangent matrix and integral lift](../binary-anchors/PROOF.md)

The new certificates all use a suffix of $a$ points of the form $(e_i,e_i,e_i)$ in the $a$ by $m$ by $m$ box. Each such point forces all entries on the three lines through its diagonal position to vanish in the annihilator. The three lines contain $a+2m-2$ positions. The sets of positions of distinct points are disjoint. For the formal argument it suffices to check each row separately. No cardinality argument is trusted.

| $a$ | $m$ | $r$ | Tensor dimension | Coordinates removed | Remaining coordinates | Prefix rows read |
|--:|--:|--:|--:|--:|--:|--:|
|12|14|62|2352|456|1896|1998|
|11|15|64|2475|429|2046|2160|
|13|14|66|2548|507|2041|2153|

In Mask.lean a candidate bit position in the suffix contributes to the mask only if the full Jacobian row is the corresponding power of two. Theorem mark_sound proves that a coordinate in that mask is zero in any annihilator. The theorem kept proves that clearing the same coordinates in each prefix row leaves the value of its dot product unchanged. Repetition of the mask in a packed integer uses the geometric formula and the previously proved no-carry multiplication. The sweep starts with the marked positions. Reverse elimination kills every unmarked coordinate. This proves the kernel theorem on the whole Jacobian.

The three Diag files contain the actual factors, suffix hints and pivot hints. Each uses decide +kernel. MaskedLift.lean reuses the previous right-inverse lift, coordinate equivalences and grid construction. Trim.lean proves the three grid witnesses and a two-way equivalence from square H2 to the remaining 90 bounded-grid statements. Each remaining tensor has dimension at least 2560. The numerical table pending.csv gives the shape, the rank and its original index in literal, using zero-based indices.

Compile Mask, MaskedLift, Diag2352, Diag2475, Diag2548, Trim and TrimAudit after the geometric-mask development. The three direct evaluations passed strict builds without a native evaluator. The equivalence does not discharge the 90 remaining inputs.
