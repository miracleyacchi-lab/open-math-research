# Opposite radial rows with fixed slopes

In a b-coordinate middle space P with b=k+1+s and m=k+2+2s, keep all
m distinct slopes t_i fixed. Given a joint separating projection from
ProjectedLayout28, we need one for which the permitted pairs of forms
(f,g) are exactly the linear combinations of its columns, where permission
means f(Y_i)+t_i g(Y_i)=0 at each opposite middle row Y_i. No independent
change of the samples, source relations or source middle vectors is allowed.

Choose a basis indexed by the disjoint union of [0,k] and s extra slots.
The model columns j=1,...,k are (e_j^*,−e_(j−1)^*). On k+2 labels let
Y_i=(1,t_i,...,t_i^k,0,...,0). Assign each extra slot to two other labels,
taking both corresponding Y_i to be that unit vector. With these choices,
all columns satisfy the equations. The k pivot values f(e_j)=0 force f and
g to be zero: apply the ordinary Vandermonde identity to the polynomial
f(e_0)+sum_j t^(j+1)g(e_j) and use the two distinct slopes at every extra
slot. The pivot restrictions of the first column components give the identity.

For variable projected columns Q^0,Q^1, let M_ij=Q^0_j+t_i Q^1_j and
A_i its square restriction to the k pivots, columns of A_i indexed by pivots.
Write b_ij=M_ij(Y_i) in the model. Change the opposite vector to

    Y'_i = det(A_i) Y_i − sum_h cramer(A_i,b_i)_h e_h.

This is polynomial in all projected column entries, annihilates every
M_ij identically by Cramer's rule, and specializes to the original Y_i:
the model A_i are unit lower triangular, and b_i vanish.

The augmented radial matrix (radials plus pivots) is thus injective on
a nonempty principal open. The pivot restriction of the first components
is surjective on a second such open. Given a radial solution, match its
pivot values with a linear combination of columns and subtract: injectivity
of the augmented matrix shows equality everywhere. This proves the exact
iff in Presents, not only inclusion in the kernel. Finally the direct and
marker tests are one polynomial matrix, injective for the supplied sample
system. Intersect this third open with the first two over the complex
numbers. The resulting projection has both properties at once.
