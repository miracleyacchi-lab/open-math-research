# Third-highest remainder with a shared negative-relation colour

Write c=b+m+2, b=(m+2)n+(m−1), m≥3. The ArcCritical27 theorem covers
m mod 3 in {0,1}. The obstruction to the old equal allocation for m=3k+2
is genuine for that allocation: three pure slots each require at least
ceil((3k+1)/3)=k+1 extra negative labels, totaling m+1>m. We do not assume
those independent local charts exist. Instead we place a shared negative
label in a **single two-slot chart**.

## Common layout

Set k=t+1≥1 and X=Option(Fin t). The rank test forces 2n≥m. Keep the
old two ordinary and m dependent slots, each with n ordinary labels.
There are 3k+1 tail labels, assigned bijectively to all dependent slots
but one. For the remaining m negative labels (one per colour) use

* k colours A_x in ordinary slot 0 and k colours B_x in ordinary slot 1;
* one colour Z with coefficients (1,1) in these two slots;
* k+1 colours D for the one remaining dependent slot.

The physical tail labels are all distinct in colour: A_x and B_x, Z,
and all but one of the D colours. Finite injections are extended to
permutations, first of the colour palette and then of the 2n ordinary
rows. In the selected dependent slot the k+1 D owners are supplied by
the disjoint arc construction at slot zero. Its donor core is conjugated
by the same ordinary-row permutation, so all exclusions and colours are
preserved. Its k−1 singleton senders are distinct D tail rows. This gives
2(k+1)+(k−1)=3k+1 tail coordinates there. All other dependent slots use
one ordinary marked pair and individual tail senders, namely a single
injection of 3k−1 senders avoiding the corresponding physical tail owner.
These are verified SlotClears instances, with a common colour/mark map.

## Two ordinary slots together

Write the tail coordinates as k pairs Q_x, two distinguished coordinates
R_0,R_1, and t=k−1 common coordinates H_i. For each ordinary column i
write P_i for its original pair of coordinates, treating a pair as the
sum of its two unit rows. On k distinct columns i(x) assign receiver
colours B_x and A_x to slots 0 and 1 respectively. Use rows
P_{i(x)} and P_{i(x)}+Q_x. Other columns use P_i in both slots. The
unmodified dependent donor rows still give the old Cauchy systems.

At tail rows A_x,B_x use singleton transfers targeting H_i if x=some i,
or R_0,R_1 respectively if x=none. At tail row Z use R_0+R_1 with its
transfer weight zero. All D tail rows are zero for this chart. For the two
functionals f,g in slots 0 and 1 the dedicated long Cauchy tests give
f(R_0)=g(R_1)=0 and f(H_i)=g(H_i)=0. The Z-colour inner rows already
vanish by the short Cauchy tests. No selected receiver has colour Z; any
other receiver of that colour is zero on both functionals. Thus the two
shared negative-relation tests reduce **simultaneously** to

    f(R_1)+g(R_0)=0,
    λ(R_1) f(R_1)+λ(R_0) g(R_0)=0.

Injectivity of λ eliminates both remaining coordinates. The old inner
rows now vanish for all colours. For colour A_x its only possibly
nonzero row on f is the receiver in slot 1 at i(x). The negative
test annihilates it; subtracting the slot-0 receiver test leaves Q_x.
The same argument with B_x and reversed roles works on g. The diagonal
tests do this also on λf and λg. Therefore both entries of each Q_x
vanish on both functionals, and the ordinary receiver tests finally
clear the two coordinates of each P_i.

This is a weighted two-slot kernel proof, not an addition of independent
local rank counts. Weighted.grid_of_weighted takes the global open step
and returns the actual GridSpan witness. The last theorem branches on
m mod 3 and uses long_rank_iff without altering the expected rank.
