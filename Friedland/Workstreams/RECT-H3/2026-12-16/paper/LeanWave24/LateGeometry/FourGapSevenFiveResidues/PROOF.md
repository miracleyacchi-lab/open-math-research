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

## B. Flexible senders at residue 3

Keep the old receivers and donors, but permit extra senders from any
unused ordinary row. Its color and disjointness from the chosen
receiver, old donors and other senders are verified before defining
the geometric row. The shared vector is the exact indicator of the
disjoint donor union. Restrict the transfer sum to this embedded union,
partition by color and apply the previously checked Cauchy clearing
(including the correct denominators). The two remaining pair variables
are then eliminated. Each slot produces a rank open in the same
variables and the verified common-open construction combines them
into a simultaneous actual tangent spanning witness and integer grid.

At b=(m+2)n+3 there are one tail transfer and two pair coordinates.
If n>=2m, the cyclic block of ordinary indices
m(floor(n/m)+1)+d (0<=d<m) lies below 2n and beyond both the old
carry and the reserve blocks. Assign the three ordinary tail labels
to the two ordinary slots and dependent slot 0. Each may send from
any other physical tail label, all of color 0. At each other slot j,
use the old reserve as pair owner and the new ordinary label of
color prev(j) as transfer, with that dependent color marked at j.
The routes are disjoint as required. Critical rank follows from n>=2m.

## C. Exact fifth-gap residue 3


For m=5 and b=7n+3 in the critical-rank range, n>=3. The verified flexible donor
chart handles all these quotients, not just the general n>=2m range.

Use special dependent slot j=0, pair owner reserve h 0 (colour 4).
Choose packed ordinary index x=n unless n mod 5=4, when choose x=n+1.
Then n<=x<2n and color D=x mod 5 is below 4. Slot 0's carry for
column i has packed index exactly i, since 0 is the base of its
rotation. Hence no carry uses x. Its color is different from the
owner's color 4 and the fact it is ordinary excludes old receivers.

Assign color D along with color 4 to slot 0. All other dependent
colors d retain the assignment j = (prev 5)^(-1) d. Thus j = D+1
has no dependent marked color and becomes the third ordinary tail
slot, along with ordinary slots 0,1. Give the three ordinary tail
labels distinct colors {0,1,2,3} \ {D}. For each purely dependent
slot other than 0, use its corresponding one of these tail colors
as sender and its old reserve as pair owner. For all ordinary slots,
send from a tail label other than the owner. Only j=0 instead uses
the old packed donor verified above. No appeal to finite ranks.

