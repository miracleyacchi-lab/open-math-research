# Widening the lower edge of the exceptional-cluster theorem

Under the same strict assumptions, replace $Y\ge W$ in (D) by $Y\ge48$, retaining $s\ge10$, $h\ge2$, $A_0\le(h-1)W$. In particular, all $48\le Y\le W$ qualify: $L-Y=J>W$ and $A_0<Y$. Only the noncyclic size-$h$ list and some numerical bounds change.

Take $48\le Y<W$, $H=J-W=2s+\delta$. For $h\le H+1$ put $W$ in $h-1$ owners, zero in one, and distribute $W-A_0$ more over the $h-1$ active owners in increments at most $Y$, all even except at most one. This is possible since
\[
 (h-1)2\lfloor Y/2\rfloor\ge(h-1)(Y-1)=W-A_0+H-h+1\ge W-A_0.
\]
For an odd total distribute one less evenly in units of two, then add one where there is spare capacity. For $h>H+1$ we have $(h-1)(Y-1)<W$ by the same identity, so $Y-1<W/(h-1)<s/2$ as $H\ge2s+1$. Start all $h$ owners at $W$. If $A_0$ is even, reduce $A_0/2$ of them by two each. If odd, increase one by one and reduce $(A_0+1)/2$ others by two each. There are enough owners since $A_0<Y$. In either construction the sum is $hW-A_0$, all positive demands are between $W-2$ and $W+Y$, and the possible single odd demand is at least $W+1$. Thus after reserving weight three it still leaves at least $W-2$, exactly the threshold of §2. Size-$h+1$ lists, cyclic case, and all genuine perturbations are unchanged.

Hall's strict inequality $hY/2>4h+17+2Y/W$ still holds by $Y\ge48$, $h\ge2$ and $W\ge90$. For §3 replace the estimate after the first lower bound for $N$ by
\[
 \frac{N-L-2ah-b}{b}>
 a(1/3-4/Y)-4s/Y-(5s+6)/b-2s/W-3
 \ \ge\
 (2s+1)/4-s/12-\frac{10s+12}{s(s+1)+49}-\frac2{s-1}-3>0 .
\]
Here $2b\ge L\ge s(s+1)+49$, $a\ge2s+1$, and the last expression is positive at ten and increasing thereafter. This gives $N\ge4a-6$ also. The bound $f(2s)-E\ge L+h+2$ follows from $Y\le L/2$, $h\le L/48$, $L\ge s(s+1)+49$. The projected rectangle inequality $5s+6+Y/(s-1)\le b$ follows from $2b\ge s(s+1)+1+Y$. The minimum cluster count satisfies $v'>Y/2\ge24$, enough in the two small pairing cases. All remaining incidence and integer-grid arguments are unchanged. No conclusion in this addendum for $Y<48$ or for a failed gate $A_0\le(h-1)W$.
