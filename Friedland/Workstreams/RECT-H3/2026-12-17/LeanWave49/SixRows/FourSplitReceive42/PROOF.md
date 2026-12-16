# Simultaneous head and tail

### Target B: preliminary independent variables

Here the A donor and the H donor are both used. In the l-dimensional
quotient modulo B pretend initially that the s selected H vectors are
free. This costs nothing: in any open rank witness we can additionally
require that the A vectors span the quotient, since l≤m. Then choose
α in (4) to realize the arbitrary selected H vectors at ε=0.

Give A all its derivative blocks. Its vectors lie initially in a head
of dimension l−s; the remaining s coordinates will be called the tail.
By (1) and (3), K(l−s)=(D+2)m+H>(D+2)m. Item 2, with M=N=m, gives
a head residual of dimension H and a nonsingular projection pencil.
This fixes u. The s tail columns are still unconstrained.

For the d ordinary H labels in P put their third vectors in the head.
By item 3 and (3), choose them so these 2d readings are independent
on the head residual. The middle vectors for these labels may also
be required to give independent functionals x↦(U x)[y_H,j] for j∈P:
this is a nonempty open since U is injective and d≤K. Assign a
different tail basis vector to each label in S. For each such label,
requiring its two ordinary readings together with
~~~
     (U x)[y_H,j]=0       (j∈P)
~~~
on its own tail column x costs d+2 independent rows. To see this,
the first d readings have kernel of dimension K−d≥2. Apply Pencil.pair
to two independent vectors of this kernel to choose the middle vector
for the two ordinary readings.

There remain b−s labels of H. The dimension still unpaid is
~~~
 H−2d+s(K−d−2) = 2(b−s)+w−sd ≤ 2(b−s).
~~~
By l≤b−s use item 3 to finish, taking these ordinary H pairs free.
The added d readings per selected tail were stipulated only for this
provisional witness; the next paragraph realizes them.

## Optional erasure refinement

Only the last b−s free ordinary pairs on B require l≤b−s. For fixed
spanning A middle vectors, deleting D of them leaves span dimension
at least b−D=K. Thus a generic K-dimensional image of U is detected
by the survivors simultaneously for each such erasure (a finite
intersection of full-rank opens). Require also that every D+1 A
third vectors are independent in the head; this is compatible with
the head test because l−s≥D+1. For any line of output, a nonzero
generator x has (U x)[y_A,j] nonzero at ≥D+1 labels. The ordinary A
readings therefore impose D+1 independent restrictions on a scalar
map to this line. The residual's pure-line intersections have dimension
at most l−D−1, hence ≤b−s under the replacement hypothesis. Item 3
gives the same conclusion. The later perturbation of the A vectors to
span the full quotient need only preserve the final injective test.

