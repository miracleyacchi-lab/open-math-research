# Uniform strips for the rectangular H2 proof

The target is the bounded-grid conclusion in the original rectangular H2. The arguments here use the existing witnesses for unequal quotients, the residual dimension bound, the adjacent width and the selected single pole. Write $s=c-b$, $r=\lceil3bc/(b+c+1)\rceil$, and
$$
u=2b-r,\quad k=2r-3b,\quad R=r-c,\quad J=3c-2r.
$$
Assume $s\ge2$ since the adjacent case has already been proved. If the tests in RectSmall fail, the quotients agree. Set
$$
 u=kd+x,\quad R=Jd+y,\qquad 0\le x<k,\quad 0\le y<J,\quad D=J-y.
$$
The original dimension bound fails only if $r<xD$. The defining ceiling gives $uJ\le kR+r$, equivalently $xJ\le ky+r$. Also
$$
 k+J=3s,\qquad r=3x+(3d+2)k=3y+(3d+1)J.
$$

## A separate interval for each quotient

Since $r\ge(3d+1)J$, necessarily $x\ge3d+2$. Since $r\ge(3d+5)x$, necessarily $D\ge3d+6$. Finally $y>0$ by $xJ\le ky+r$. Applying these bounds to $b=(3d+1)s+x+y$ gives
$$
 (3d+1)(s+1)+2\le b\le (3d+4)(s-1)-3. \tag{1}
$$
These intervals are disjoint. For any $j\ge0$ all formats with
$$
 (3j+1)(s-1)\le b+2,\qquad b\le(3j+1)(s+1)+1
$$
are therefore covered unconditionally. Indeed a possible quotient is either less than $j$ or at least $j$, contradicting the two respective bounds. Moreover (1) implies $2d+4\le s$.

## Stronger bounds using the rank inequality

We claim $4d+5\le s$, and $6d+6\le s$ when $s$ is even. If either conclusion fails, then $s\le6d+4$. In the case $J\le k+4$, subtracting the two formulas for $r$ gives
$$
 x+D=s+(d+1)(J-k)\le s+4d+4.
$$
The strict inequality on the residual product gives $x(D-3)>(3d+2)k$. As $D>3$, four times the left side is at most $(s+4d+1)^2$. On the other hand
$$
 4(3d+2)k-(s+4d+1)^2\ge(s-2d-2)(8d+8-s)-1\ge0.
$$
This contradicts the strict inequality.

For $J\ge k+5$, eliminate $y$ from $xJ\le ky+r$ using the two formulas for $r$. This gives
$$
 ((3d+1)k+3x)J\le (3d+2)k^2+3kx+9x+3(3d+2)k.
$$
If $J=k+5$, the sum $k+J=3s$ forces $s$ odd. A failure then gives $s\le4d+4$, hence $k\le6d+2$. Substitution yields $6x\le k(k-6d+1)\le3k$, impossible since $x\ge3d+2$. If $J\ge k+6$ then $k\le9d+3$ and substitution gives $9x\le k(k-9d)\le3k$, again impossible.

Substituting the resulting bounds for $d$ into (1) gives unconditional grid witnesses for
$$
 (3s+1)(s-1)<4b+12,\qquad\text{or}\qquad
 s\text{ even and }(s+2)(s-1)<2b+6.
$$
The inequalities are strict. For example $(b,c)=(53,62)$ has $s=9$, $r=85$, $d=1$, $x=10$, $y=7$ and $D=9$. Here $(3s+1)(s-1)=4b+12$ and the direct test fails. This only marks the limitation of the test.

The prior theorem through $b=12$ and the earlier far-edge theorem remain in force. The exact equivalence still leaves complex witnesses on an infinite family of admissible intervals. The derivation uses no conjectured open-locus or independent-moment assertion.

In CapacityAudit.lean the unique possible interval index is identified as $\lfloor(b-s)/(3s)\rfloor$. This follows by dividing (1) after subtracting $s$. The theorem by_dimensions uses the resulting explicit test and needs no search over the index.

## Files and verification order

Build the previous rectangular development through FourLift. Compile Resonance, Sharper and ResonanceAudit. The general inequality in ParityDepth needs only Mathlib tactics for linear combinations of inequalities and ring normalization. Compile it before CapacityWidth and CapacityAudit. The audit modules print the dependency and target information. The grid witness results have no external rank-check assumption. The statement iff_left is an equivalence with a remaining family, and does not prove the latter.
