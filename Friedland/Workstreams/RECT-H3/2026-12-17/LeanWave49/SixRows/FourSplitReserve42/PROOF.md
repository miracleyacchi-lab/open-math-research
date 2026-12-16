# Matching the head and reserving a pure output detector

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


