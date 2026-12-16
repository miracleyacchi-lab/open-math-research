# Four rows: arbitrary-colour extremal tail and a flexible-sender chart

Write c=b+m+2, m>0. These routines produce the geometric GridSpan of
the previously verified four-row Many/Offset/TailPlus/Unary charts.
Their rank 2b+m is critical exactly when m(m+4)<2b+m+4 (for b>=4).

## A. Extremal residue b mod (m+2)=m+1

Let b=(m+2)n+m+1, m>=2, n>0 and m<=2n. Begin with the old chart with
n ordinary receivers at each of the m+2 slots. The m+1 extra
ordinary labels are assigned to the first two ordinary slots and all
except the last dependent slot. In the tail, color the first m
positions distinctly by Z/m and repeat 0 on the last position.
For each ordinary extra owner, send the remaining m-1 colors
from the canonical palette section, shifted cyclically away from
the owner's color. Even where the color is repeated, no sender equals
the receiver. Mark all m dependent colors at the single remaining slot
and send colors 0 through m-2, taking its old reserve as the pair
owner. These are legal routes in the proved simultaneous TailPlus
chart. Its Cauchy tests form one augmented square block for each
used color; a distinct-eigenvalue pair clears the last two coordinates.

Under exact critical rank, m<=2n+1: multiplying the contrary
m>=2n+2 by m+2 contradicts m(m+4)<2b+m+4. Thus m<=2n follows
automatically for even m and only the quotient m=2n+1 is unhandled.

