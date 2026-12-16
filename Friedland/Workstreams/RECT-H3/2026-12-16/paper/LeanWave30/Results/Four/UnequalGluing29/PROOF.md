# Independent two-sided data imply actual grid witnesses

This packet extends the even-rank gluing to unequal lists. Its main
theorem is conditional on two explicit scalar tests, not on a tangent
rank assumption. It also records the arithmetic of the four-row residue.

Write m,n for the two label counts, l=c−n, L'=c−m. Fix two separately
injective lists of slopes t,T and exponents u,v. In one direction the
unknowns are two lists f,g of l middle forms and a list A of m auxiliary
forms. Dual(t,T,z,u,y,Y) means that the following system has zero kernel:

    f_r(Y_i)+T_i g_r(Y_i) = 0,
    f(z_i)(y_i) = g(z_i)(y_i) = 0,
    diff_u(t_j,t_i) f(z_i)(y_j) = A_i(y_j).

Here f(z_i)=sum_r z_ir f_r. The reverse system exchanges t,T and m,n
and uses its own L' sample slots, exponent, and middle families. The
two initial choices of middle families need not agree.

The matrices are linear in the pair (y,Y). Take the affine line from
the first pair to the reversed second pair. Each endpoint provides one
injective matrix, giving a nonempty principal open on the line. The
intersection gives a common pair with both tests injective. This also
implies separation of every middle form, by testing only A.

For the common pair first lift each independent test to the full c-space:
replace the l slots by c unknowns per form, impose that each opposite
third vector is in the kernel, and use the other list of third vectors
as ambient samples. Put the opposite vectors on n coordinate axes and
embed all l old samples on the complement. This specialization proves
one ambient test. Repeat in the other direction and intersect again,
this time on the affine line of the two *third*-vector families. The
two genuine third lists are now simultaneous. No generic choice of a
quotient basis is needed.

At parameter zero the actual own-plane pivot, followed by separation
of middle forms, gives precisely the new vanishing on the opposing
third vectors. The remaining radial, direct and completion equations
are the two ambient systems just constructed. Thus all four components
of a conormal vanish. One joint affine perturbation in the first
factor, with independent exponents and slopes in the two families, now
gives an actual nonzero parameter with zero conormal. At nonzero
parameter the extra completion equations follow from genuine arms by
the exact divided-difference identity of ActualDiff28. The standard
Twin.transported_grid step proves GridSpan 4 b c (m+n).

OddParams29 separately proves the ordinary second capacity from the
first, and shows that every positive deficit satisfies the complete
numerical list Paired in that source. The actual data for each side are
supplied by a separate layout construction, not assumed for all formats.
