# Dilated ribbons: use a common divisor on the pure residual slab

Depends on WideRibbon36 and Early35Unit. Take d=e·g and excess m·g.
Under g,e,n≥1, m·n≤q and q+d≤(d+1)·e·n+m·n, dilated_piece proves an
actual ribbon on (d+2)×q×(e·n) with q−m·n owners and consistent inherited
C arms. The residual pure slab is obtained by repeating a transposed
n×n sparse frame of pole multiplicity g, not g separate frames.
WideDilatedTiling36 handles an optional m+1-strip allocation when
q mod m ≤ floor(q/m)+g, including a final count of zero. Neither module
alone asserts that the global chart exists at all parameters.
