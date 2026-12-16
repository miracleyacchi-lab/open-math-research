# Regular coordinates survive one deletion

Let H:PairData k l m D δ. On the M=m−δ regular labels take distinct
nonzero nodes t_i. Omit the D markers from the reversed Vandermonde
dual columns, retaining precisely k+D+1−δ=b−δ coordinates. The marker
positions are distinct by the compact block inequalities. For each
retained coordinate p, its reversed row recovers the standard basis
vector p from the regular middle vectors y_i, while each omitted row
gives a relation ∑_i w_i y_i=0. In this normalization w_i is a pure
power of t_i and is nonzero. Fixing any omitted row (D≥δ>0), this
relation recovers any erased middle vector from all the others.
Thus removing an arbitrary twin from the regular list still leaves a
spanning family. Distinctness alone suffices for the full-span and
zero-row identities; nonzero nodes are used explicitly for erasure.

# Padded endpoints: exact carry

Use the exact hypotheses in PairData. At cut j, let s_j=l−(jm mod l).
Thus s_0=l, and s_j=l at every exact interior alignment. Let v=m mod l.
The same calculation that fixes each width gives

* if v<s_j: width j=q+1 and s_{j+1}+v=s_j;
* if v≥s_j: width j=q+2 and s_{j+1}+v=s_j+l.

In particular no restriction is asserted on an outgoing endpoint at v=s_j.
Using kl=(D+2)m+δ and the floor identity of PairBudget30, the last
available tail has exactly δ positions. These are arithmetic statements.
They do not establish the spectral specialization or force any coefficients
to vanish without the necessary local equations.
