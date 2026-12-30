# Pair5 exact direct partition solve (formal simplification)

This is the very same independently reviewed physical construction of
V24-MARKED-SENDER-SINGLETON-ACTUAL-TRANSFER.md, not a new rank test.
All a25, k6, d=(5,5,4), group sizes and two auxiliary true private rows
remain unchanged. In the first two colors, the annihilator list of each
H is equivalently an equality partition of six marked coordinates:
  H1: {0,1,2}; H2:{2,3}; H3:{3,4}; H4:{4,5}; H5:{0,1}.
Other coordinates singleton classes. Put one actual ordinary source X_mark
row per class, its indicator vector. Then these physical rows form a basis
of H and sum to exactly all ones. Third color's first group partition is
{1,2}; other groups all singleton. This makes all ordinary source vectors
explicit integers 0/1 and removes the abstract choice of H basis.

For each first-two color separately, write the given desired residual
matrix as R_g(i), g=0,...,4, i=0,...,5. Let chain d0=R0(0)−R0(1),
d1=R0(1)−R0(2), d2=R1(2)−R1(3), d3=R2(3)−R2(4),
d4=R3(4)−R3(5). Choose u5=0 and u_i=Σ_{j=i}^4 d_j for i<5. These
are literal marked-row private B coefficients (one per owner in color).
Choose ε=R4(0)−R4(1)−(u0−u1), the one actual additional private
marked-col0/selected-tail-row coefficient for this color from prior note.
Then R_g(i)−u_i−1_{g=4,i=0}ε is constant on every equality class of H_g.
Ordinary B-velocity coefficient for a class label is that literal common
value, giving exact full residual equality (arbitrary ℂ values R).

Third color: choose u1=R0(1)−R0(2), others zero. The residual R_g(i)−u_i
is constant on all classes (only first group equality {1,2}). Ordinary
class coefficients again give exact residual. No additional private row.

The source-only formal arithmetic identities are in
FBMarkedSingletonPartitions.lean (SHA256 95d5778373dcc75489ac800cc5318013ccde71ae42a207bbea79e8ab8cd8713f).
The true actual tail matrices, α on the selected physical labels, receiver
coordinate F and the two real tail×marked-column0 rows remain exactly as
in the previously independently audited structural proof. No new rank
computation; all variables are symbolic R, only finite class identities
are reduced. No Lean acceptance asserted.
