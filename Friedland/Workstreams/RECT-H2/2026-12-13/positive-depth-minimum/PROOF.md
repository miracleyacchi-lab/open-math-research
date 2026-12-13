# First dimension missed by the direct quotient test

Take an allowed rectangle with $b+2\le c$. Write $s=c-b$, $r=\lceil 3bc/(b+c+1)\rceil$, $u=2b-r$, $k=2r-3b$, $v=r-c$ and $J=3c-2r$. The direct filter is GapBound.Test from RectSmall.lean. If it fails, the two quotients agree. Write $u=dk+x$ and $v=dJ+y$ with the Euclidean remainders. This note concerns $d\ge1$.

## The bound

The positivity of $k,J$ and the path identities in global_path_parameters give
$$
k+J=3s,\qquad b=(3d+1)s+x+y,\qquad
r=3x+(3d+2)k=3y+(3d+1)J.
$$
The ceiling implies $uJ\le kv+r$, hence $xJ\le ky+r$. Failure of the capacity test gives $x(J-y)>r$, so $y\ge1$ and $x\ge3d+2$. By the previously proved parity bound $s\ge4d+5$.

When $s\ge4d+6$, substitution gives $b\ge12d^2+25d+9\ge12d^2+22d+11$. It remains to handle $s=4d+5$. In this case
$$
x+(2d+1)k=y+3d+(2d+1)(6d+5).
$$
If $k\le6d+4$, then $x\ge y+5d+1$ and $J\ge k+3$. This contradicts $xJ\le ky+r$ by replacing $r$ with $3y+(3d+1)J$. If $k\ge6d+6$, the identity gives $x-y\le d-1$, hence $x+y\ge3d+6$. In the last case $k=6d+5$, we have $x=y+3d$ and $J=6d+10$. The lower bound on $x$ forces $y\ge2$. Equality gives $x(J-y)=r$ and is excluded. Again $x+y\ge3d+6$. Thus every missed instance with positive quotient satisfies
$$b\ge B_d=12d^2+22d+11.$$

GapBound.early proves a bounded witness strictly below this threshold using the direct test. GapBound.positive44 handles all positive left quotients up to $b=44$. GapBound.slice_iff gives an equivalence for either quotient class, with earlier solved ranges removed. The parameter $p$ selects the quotient class.

## Sharpness of the arithmetic filter

Take $b=B_d$, $c=B_d+4d+5$ and $r=18d^2+36d+19$. The slack $r(b+c+1)-3bc=6d+4$ lies in $[0,b+c+1)$, proving the ceiling. Now $k=6d+5$, $J=6d+10$, $x=3d+3$, $y=3$. The capacity deficit $x(J-y)-r=3d+2$ is positive. The direct test therefore fails exactly at this lower boundary for each positive $d$. The first examples are $(45,54)$, $(103,116)$ and $(185,202)$. This proves sharpness only for GapBound.Test. It does not disprove the tensor statement for any of these dimensions.

The Lean proof uses the variables of the official formula and separates the pure inequality (lower_depth), its application to the quotient test (cutoff), and the sharpness example (first_expected and attains).
