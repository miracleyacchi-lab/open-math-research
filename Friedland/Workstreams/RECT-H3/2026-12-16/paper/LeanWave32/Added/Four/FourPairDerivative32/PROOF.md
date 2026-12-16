# Restoring the omitted derivative exactly

For arbitrary genuine first-jet data with F annihilating all order-zero
arms and G compatible, consider the first plane x_i=a+t_i b,
q_i=t_i^p u+t_i^r v. Put

    H(i,j) = [t_j,t_i] T^p F(u,y_j,z_i) + [t_j,t_i] T^r F(v,y_j,z_i).

Here the divided difference is the polynomial sum defining Bins.diff,
including its diagonal value. If t_j differs from t_i, Jet.secant gives
H(i,j)=G(b,y_j,z_i). For j=i the two sides vanish by the two A-arms.

At a partner i of a single regular label ι(s), the unknown entry is
exactly H(i,ι(s)). Take one regular relation w₀ among the middle factors
with w₀(s) nonzero. If its completed scalar row
∑_j w₀(j) H(i,ι(j)) vanishes, subtract ∑_j w₀(j) G(b,y_{ι(j)},z_i)=0.
All summands except s cancel. Division by w₀(s) recovers the missing
entry. Consequently the weighted H sum vanishes for *every* regular
relation w, even if w(s) is nonzero. This uses a single partner scalar,
not a genericity assumption or a new independent family of velocities.
The existence and simultaneous realization of suitable partner scalars
is a distinct obligation. No new unconditional dimension case is claimed.
