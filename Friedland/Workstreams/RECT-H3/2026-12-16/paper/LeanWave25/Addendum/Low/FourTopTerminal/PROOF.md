# Arbitrary actual donors and four-row fifth-gap certificates

## Donor chart

For m,n>0, T finite and b=(m+2)n+2+|T|, each of m+2 slots uses
an injection from all pairs (color,column) into actual labels,
preserving color and avoiding the n receivers. A separate list
sends |T| extra transfers in distinct colors; they avoid core senders,
receivers and the owner of the last pair. Core donors may lie in the
tail. There is no m≤2n requirement.

Use the indicator of the disjoint donor union as the transfer vector.
Receiver i has both ordinary coordinates of column i, a core sender
has the literal coordinate of its color and column, and each extra sender
has one additional coordinate. Restriction along the injection produces
the checked Cauchy tests. Extra senders use an augmented square test.
The old pairs and the final pair owner, with their eigenvalue multiples,
clear all remaining coordinates. Common-open assembly in the Many chart
then gives actual GridSpan, not just an abstract rank condition.

## Finite certificates

For every GF3Data module listed in ORDER the packed right inverse
is verified against the literal tangent Jacobian over the ternary field.
The input points and replay_ternary.py allow an additional independent
arithmetic check. The Lean theorem check=true is interpreted by
Ternary.ternary_grid. See THEOREMS.json for the actual composed scope.

## Exceptional quotient of the top residue

For b=(m+2)n+m+1, m≥2, m(m+4)<2b+m+4, the checked previous inequality
gives m≤2n or m=2n+1. Only the latter is new. It implies n>0. Ordinary old
labels supply colors 0 through m−2 once each. The tail of size m+1 supplies
all colors plus one extra copy of m−1. Rotate the dependent labels by the
column. Replace a forbidden sender in the receiver row by the old ordinary
label of the lost color, except for m−1 where one of the two tail copies is
used. Since n<m, a color is lost at most once per receiver.

At each ordinary-tail owner p choose a copy of m−1 different from p for
the core. Send the m−1 colors cyclically after the owner's color using
the opposite copy for m−1. Thus no extra sender can equal a core donor
or owner. At the remaining purely dependent slot k=m−1 all dependent
labels are marked. The lost colors are m−1 and early column residues,
never m−2. Take the ordinary label of color m−2 as pair owner and send
from the tail palette in colors 0 through m−2. This constructs every
required route, including (4,20,27) at rank 45.

The eight finite certificates and replay tool are in dependency ActualDonorsAndEightChecks; they are not duplicated in this addendum.
