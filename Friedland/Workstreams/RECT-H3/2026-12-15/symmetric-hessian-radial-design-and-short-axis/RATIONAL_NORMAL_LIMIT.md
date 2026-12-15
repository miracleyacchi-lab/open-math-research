# A rational-normal first-factor specialization cannot cover wide odd H3

**M (obstruction to an architecture, not a counterexample
to generic H3).** Let a=2n+1 be odd, Work over C. For b,c,r
satisfying floor(r/b)=floor(r/c)=n, put
b_L=b(n+1)−r and c_L=c(n+1)−r. If
\[
 b_Lc_L>r(a-2),                                                   \tag{*}
\]
there is no full tangent witness whose first factors all lie on
one rational normal curve in P^{a−1}, even allowing coincident
first factors. Other factors are completely arbitrary. No
restriction is asserted on general first factors.

Choose the standard normal curve after GL(A), and first take
distinct marked parameters t_i∈P¹. A trilinear form restricted in
the first axis is then a b×c homogeneous polynomial matrix M(t)
of degree a−1, unique since the first curve is the whole degree
a−1 Veronese. The literal tangent annihilator conditions are
\[
 M(t_i)z_i=0,\qquad y_i^T M(t_i)=0,\qquad
 y_i^T M(t)z_i\equiv0\quad\text{for every }i.
\]
Define E_Y⊂O^{b} and E_Z⊂O^{c} on P¹ by the respective
elementary modifications imposing y_i^T and z_i^T at t_i.
For example E_Y is the kernel of the surjection
O^b→⊕_i O_{t_i} given by those nonzero functionals; it is
a vector bundle of degree −r. E_Z is analogous.

In local constant bases at t_i with y_i,z_i first coordinate
covectors, a section of (E_Y⊗E_Z)(a−1) has first row and first
column divisible by a uniformizer, and corner divisible by its
square (the elementary modified generators are t e₁,e₂,…).
Thus every section already satisfies both value constraints
and has double zero at t_i in its scalar corner
y_i^T M(t)z_i. To force that corner identically zero costs at
most a−2 more linear restrictions at i: homogeneous degree
a−1 forms divisible by the square of the linear factor
of t_i are an (a−2)-dimensional space. This is equally true
at infinity. Imposing the remaining corner identities in
this section space gives a genuine subspace of all original
conormals.

The generic elementary modifications split balanced. To see this
directly, keep the marked parameters distinct and take coordinate
y_i with counts n or n+1 per coordinate, and independently do
the same for z_i. Repeated second or third coordinate vectors
in this specialization are allowed; the marked parameters
remain distinct. This realizes
\[
 E_Y=O(-n)^{b_L}\oplus O(-n-1)^{b-b_L},\qquad
 E_Z=O(-n)^{c_L}\oplus O(-n-1)^{c-c_L}.
\]
The two vanishing tests h⁰(E_Y(n−1))=0 and h¹(E_Y(n))=0 persist
on dense opens by semicontinuity and force precisely this split by
Birkhoff–Grothendieck and degree; same for E_Z. One can apply
semicontinuity since the overall family is a vector bundle:
with distinct marked parameters their closed sections are disjoint
and locally a modification by a single nonzero functional is
locally generated as above. Parameter space of distinct
parameters and arbitrary nonzero projective marks is irreducible.
Hence generically h⁰((E_Y⊗E_Z)(a−1))=b_L c_L (the only
summing twist 0 is n+n), and on all points in that parameter
space upper semicontinuity bounds this dimension from below
by b_L c_L. The additional r(a−2) scalar conditions cannot
annihilate the whole space under (*).

The first-parameter coincidence case follows **without** need
to use simultaneous elementary modifications at a collision:
the original full tangent map is algebraic in all factor
parameters, and its full-size minors vanish on the dense
distinct-parameter open; they vanish identically on the
full product, including all collisions. This is not an
argument that coordinates themselves are generic.

First concrete strict family: a=5, b=2u, c=2u+1, u≥5
(here c<L=2u+3). Its actual critical count is r=5u−2,
floor(r/b)=floor(r/c)=2, b_L=u+2,c_L=u+5. The lower bound
on conormal dimension furnished by this architecture is
\((u+2)(u+5)-3(5u-2)=(u-4)^2>0\).
In particular strict (5,10,11), r=23 has a nonzero annihilator
for every such first-curve configuration even though this
says nothing against its actual general H3 witness.
For fixed odd a and any fixed gap 1≤c−b≤a−3, the
hypotheses eventually hold, since r/b,r/c→a/2 and
b_Lc_L∼b²/4 versus r(a−2)=O(b).

## Degree sensitivity of the count
For a fixed basepoint-free immersed generically rational first curve of degree D≥a, whose coordinates span an a-dimensional linear system W in H^0(O(D)), intersect the tensor-modified section space with W⊗B*⊗C*. This uses at most (D+1−a)bc further equations. At generic distinct parameters the linear system separates the value and first derivative, so the residual radial equations still cost at most r(a−2). Under the balanced splitting above, when D≥a all summands in the tensor modification have degree at least −1, and its h^0 equals (D+1)bc−r(b+c). The resulting dimension lower bound reduces exactly to abc−r(a+b+c−2), which is nonpositive at the expected critical rank. Thus the obstruction computed above depends materially on the minimal-degree rational normal curve. This observation does not prove that higher degree rational parametrizations yield full-rank witnesses.

References: [Grothendieck's original splitting theorem](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/AG/AG-25.pdf),
standard upper semicontinuity of coherent cohomology in proper
flat families.
