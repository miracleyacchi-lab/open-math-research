# A first-jet criterion using the literal conormal map

Over the complex numbers let A:V→W be the actual simultaneous
conormal test, B its first-axis derivative for arbitrary label velocities.
If A f=0 and A g=B f always imply f=0, then for some nonzero e
the map A+eB is injective. Indeed, for Q:W→W/im A the map
f ↦ (A f,Q B f) is injective by hypothesis. The verified pencil lemma
gives a nonzero e at which f ↦ (A f+e B f,Q B f) is still injective.
At that value the second component is implied by the first by applying
Q and cancelling e. Only the domain V needs a finite coordinate injection;
no choice of independent rows or genericity hypothesis is being smuggled in.

For the conormal map take the three actual tangent arms at each
(x_i,y_i,z_i) and perturb x_i to x_i+e q_i. The exact first-order
system on F,G is that F annihilates the original three arms and

    G(a,y_i,z_i)=0,
    G(x_i,p,z_i)=F(q_i,p,z_i),
    G(x_i,y_i,w)=F(q_i,y_i,w)

for every label i and arguments a,p,w. Subtraction proves

    F(q_j−q_i,y_j,z_i) = G(x_j−x_i,y_j,z_i).

If x_i=a+t_i b this gives the usual divided row for t_i≠t_j.
If x_i=x_j and q_j−q_i=u d for u≠0, the same identity, in both
orientations, gives F(d,y_j,z_i)=F(d,y_i,z_j)=0. These are literal
consequences even at a collision. All velocities and counts are arbitrary.

Jet.grid uses an actual coordinate injection on trilinear forms for
every first-axis size and invokes the checked conormal-to-integer-grid
bridge. This is a sufficient-condition theorem. It does not manufacture
a configuration meeting the zero-kernel hypothesis.
