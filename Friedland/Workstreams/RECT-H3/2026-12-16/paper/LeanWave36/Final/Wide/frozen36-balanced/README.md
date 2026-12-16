# Exact balancing at low excess

WideBalanced36 and WideBalanceFinal36 augment WideGeneral36, not a recheck
of a finite table. For Strict a b c, s≥1, s+2≤min(a,q), q|c and
qR=(q+s)c, the quadratic sufficient condition s²≤q can be replaced by
q%s ≤ floor(q/s)+1 when (a−2)(q−1)≤b. This is exactly the balanced
spare-capacity test q−1 ≤ (s+1)floor(q/s). The proof includes t=0
(the second strip count is zero, so its individual capacity must not
be imposed). A height lift allows a=d+2+qk, 2≤d, s≤d with the reduced
width condition d(q−1)≤b. Output is GridSpan at expected; no genericity
or ad hoc rank witness is assumed. This is not general H3.
