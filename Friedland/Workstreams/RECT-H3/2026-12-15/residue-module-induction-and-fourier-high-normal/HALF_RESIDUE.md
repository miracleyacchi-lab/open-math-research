# All half-unit residue ratios in the five-row construction

**M+C.** In strict H3 with \(a=5\), put \(d=2n,\ E=(2m+1)n\).
Then the actual tangent map is onto for every \(m\ge3,n\ge2\),
and for \(m=2,n\ge6\). The result includes all admissible
third-axis lengths with these \(E,d\) values. This removes the
large-\(m\) threshold of the general module theorem for this
particular ratio and first dimension.

Use the two-dimensional large module and induction of
[MODULES](MODULES.md) with \(v=2,\ q=1,\ \ell=2\).
Here \(Z=2m+1,\ b=(2m-1)n-3,\ H=2n+2,\ f=2n+3\);
the small-normal condition follows from \(m,n\) as stipulated,
so the actual multiple-cut realization has \(u=2\).
Only full two-row blocks are needed in this proof; when there
is one extra row, the ordinary full normal-sum theorem gives
its capacity \(m\). Total capacity is \(\lfloor hE/d\rfloor\).

For \(m=2\) use \(n-6\) large modules, and 15 one-coordinate
small modules containing five distinguished labels in different
modules. The two-row capacities of the small modules are all
four. For a subset of size \(z\le4\), their total rank is at
least \(15z-z=14z\ge12z\); at size five it is 60, because
a small module has at most one selected label. Hence all
subset Hall--Rado requirements hold after adding the large modules.

For \(m\ge3\) use \(n-2\) large modules, and seven small modules
with balanced sizes \(b_j\) totaling \(4m-5\).
Choose \(2m+1\) distinguished labels among the small modules
by filling a least occupied module first and breaking ties
by larger size, then by index. This is feasible since total
size \(4m-5\ge2m+1\). Write \(q_j^{\,0}\) for the resulting
counts. Now the small-module target dimension is \(4Z\); for
each subset of size \(z\) we need the contribution at least \(4z\)
to go with the \(2(n-2)z\) large-module dimensions.
For \(m\ge15\), the occupancies are balanced, since the
smallest size \(\lfloor(4m-5)/7\rfloor\) is at least
\(\lceil(2m+1)/7\rceil\). The saturation point satisfies
\[
 z_0=\max_j(2(b_j+1)+q_j^{\,0})
       \le(10m+23)/7\le 4Z/5 .
\]
The same concavity estimate as in MODULES gives the needed
\(4z\) from small modules below saturation, with the whole
\(4Z\) available above.

For \(3\le m\le14\) the finite **arithmetic**, not tangent-rank,
replay verifies all the inequalities explicitly. For each \(z\),
it minimizes \(\sum_j\min(z-q_j,2(b_j+1))\) over
\(0\le q_j\le q_j^{\,0}\) and \(\sum q_j=z\) by a direct
seven-step integer dynamic program. Hence even the worst
distribution of an actual subset suffices. This test has no
restriction on \(n\), which enters only the count of large modules.

The actual graph cuts, disjoint assembly, and integer witness
then follow as in MODULES. No assertion is made for \(m=2,n<6\)
by this proof, nor for arbitrary residues.
