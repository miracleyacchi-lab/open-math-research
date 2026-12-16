# Every middle-axis denominator through four, and a sparse residual

Compile WideQuarter34 after WideQuartRegistry34, WideCores34 and
WideBlocks33. WideFourth34 also imports WideFinal29. WideQuarterTail34
imports only WideQuarter34. Logs are the checked per-module excerpts.

For every strict H3 triple with 13≤a≤24, 65≤b, L<c, 3b<E and b∣4R,
wide_four proves the actual GridSpan a b c R. No core, parity, finite
dimension, or geometric hypothesis is required beyond that region.
wide_through_four gives SpanAt for b∣4R or b∣3R.

The odd cases use the exhaustive 150 rates in frozen34-data, not a
finite scan of b or c. For b=4n and p=4R/b, the recorded exact sizes
are 1 alone, two consecutive values among 2..5, or 3 and 5. Every
n≥17 is covered by an explicit linear combination. Core.extend and
the stable pure-arm theorem supply arbitrary tail lengths, followed by
true block gluing and projection. Even p uses the already verified
denominator-two theorem. The separate quarter_tail theorem combines
a funded quarter core with an arbitrary width d and sparse charge u;
see its statement for the price and owner inequalities.
