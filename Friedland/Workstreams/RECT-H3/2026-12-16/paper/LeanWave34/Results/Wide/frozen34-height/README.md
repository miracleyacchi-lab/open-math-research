# All widths, genuine denominator-four third-axis rates

The public result exact_quarter_third requires Strict a b c,
13 ≤ a ≤ 24, c ∣ 4R, and ¬ c ∣ 2R. It proves GridSpan a b c R for
**every** b from a onwards, not just b ≥ 65. For b ≥ 65 the
all_quarter_third_wide corollary drops the non-divisibility condition.
The stronger primitive transposed_odd has no upper bound on a:
a ≥ 13, 4R=p c with p odd ≤ 47.

The first two modules emit kernel-checkable split trees at 88 anchors,
one for each odd p = 5,…,47 and first-axis residue modulo four. They
import WideRecord29. No external heuristic result is trusted. Height
lifting by multiples of four (WideHeight34, imports WideCores34 and
WideAnchors34) preserves the exact marked budget using the pure arms
of the original owners. The anchor is small enough by WideLowBounds34
(imports WideBackFinal30). At the target width the actual block is
extended using Core.extend, repeated and projected. WideQuarterThird34
imports both WideHeight34 and WideLowBounds34.

Only the stated third-axis rate family is concluded; this is not a
discharge of the unqualified smallWide obligation.
