# Four rows, even critical rank: actual tangent-to-grid lift

For every Strict(4,b,c), write R=ceil(4bc/(b+c+2)). If R is even,
the Lean theorem even_all proves GridSpan(4,b,c,R). No assumption on
the size of the gap, on divisibility of b, on asymptotic size, or on a
finite roster is present. The short case c≤b+2 uses G59.short_four.
The long case even_long is separately proved for 4≤b, b+3≤c≤3(b−1),
R even; this includes the upper equality without changing Strict.

## The interpolation budget is exact

Put R=2m, D=m−b, k=b−D, l=c−m. From the ceiling and the stated bounds
on c we have 2b<R≤min(b+c−2,3b−2), c≤R. Thus D>0, k,l≥D+2, l≤m.
These imply m<kl. Expanding 4bc≤2m(b+c+2) gives kl≤(D+2)m. These
are precisely the hypotheses of grid_bins, which creates Shape and
uses both_realized from Bilateral28. That theorem provides distinct
slopes t_i, a common array z_ir of sample vectors, and two middle
families y,Y with the two opposed systems jointly injective.
The families and their observations are constructed, not hypotheses.

## The augmented rows are consequences, not additional tangent arms

Take four basis directions a,b',c',d. In one family the first factor
is a+t_i b'+e t_i^u c'. For any probe F killing the three genuine arms
at every label, consider its C-arm at j evaluated at Z_i and its B-arm
at i evaluated at y_j. Subtraction for distinct i,j and division give

    diff_u(t_j,t_i) F(c',y_j,Z_i) = −e⁻¹ F(b',y_j,Z_i).

At i=j both sides vanish by the A-arm, for every e≠0. Thus the vector
in j on the left belongs to the image of ordinary evaluation of a
middle form at the y_j. Its image in the quotient by that range is
zero. This last linear row does not depend on e. Add those rows to
the genuine arms and do the same in reverse, with c',d,a in place
of a,b',c'. The resulting two-sided system is affine in e.

At e=0 the ordinary own-plane pivot kills each component on its own
third vectors: the middle evaluations separate forms because the
Bilateral auxiliary-only subsystem is injective and m>0. Use m third
basis vectors W_i and l slots S_r and take Z_i=W_i+sum_r z_ir S_r.
For c',d the unknowns left are then the middle forms on S_r. The
other C-arm gives their radial equations and the two A-arm tests
give their sample equations; the quotient rows are exactly existence
of the Bilateral auxiliary forms. By injectivity, both components
vanish. In reverse, write W_i=Z_i+sum_r z_ir (−S_r); the same proof
kills a,b'. Basis expansion now gives F=0.

There is consequently a nonzero parameter where this joint pencil
is still injective, by the proved finite-source pencil lemma. At that
parameter every genuine annihilator already satisfies the quotient
rows and so is zero. Twin.transported_grid takes the actual factors
with 2m labels to the original Target.GridSpan, including the fixed
grid and the quantifier order with a single witness for every target.

This is the even-rank four-row theorem, not a claim for all odd
critical ranks, all firstAxes, or the whole official H3.
