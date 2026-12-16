# Actual sparse pure-arm theorem

RectangularH3.Wide29.Poles.sparse_pure, all natural dimensions:
b>0, m+2≤a, b+m+p=ab, (b+m)c≤by imply
Split26.NatRealized a b c 0 0 y p.
No rank, seed, coordinate-independence, or transfer hypothesis.

The proof composes the actual dual equations from WideEdge33 and the
cyclic detection theorem with WideDual32. It relabels (m+1)+1 rows
and b+m(b−1) C-arm labels and pads extra first-axis dimensions by
pure C planes, using WidePureTail31. Build after these three imports,
Lean 4.33.1. The checked log is a per-module excerpt of the batch run.
