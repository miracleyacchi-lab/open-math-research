# Remaining mixed-arm problem: every individual group is injective at every mixed point
For all odd a>=9,m>=a use the floor allocation in PROOF.md. Let G range over the p pair groups and the one triple, let d_G=2 or 3 and z_G=T or U3. Let W_G be the actual local conormal after all r first arms and its own z_G full tangents. For each mixed pair (y_j,z_j), a local first vector x_j^G defines a map

    M_{j,G}: W_G -> (B/<y_j>)^* ⊕ (C/<z_j>)^*,
    F -> (F(x_j^G,-,z_j),F(x_j^G,y_j,-)).

The quotient is well defined since F(-,y_j,z_j)=0. Every M_{j,G} is generically injective, simultaneously for all j,G. Proof: z_G+1 own full points and r-z_G-1 outside first arms change the signed local corank by -L, where L=2m-2. The original raw corank is L(d_G*r/a-z_G)-d_G*S/a < L, with S=r(a+L)-am²>=0. For pairs T+1<=m because am/2-am²/(2m+a-2)>=a(a-2)/6>1, so r<am/2. For the triple 3m-2U3>=7 gives 3m-2(U3+1)>=5. Thus both local exact rank theorems apply to the promoted point and the new conormal is zero. This is exactly injectivity of M_{j,G}; every nonempty rank open meets in the common actual-factor parameter space. No new independence assumptions.

The remaining global condition is injectivity of

    (F_G)_G -> (sum_G M_{j,G}(F_G))_{j=1..k}

from ⊕_G W_G to the k-fold direct sum of the long-arm quotient spaces of dimension L. The sum of domain dimensions is <=kL. Individual injectivity and total dimension are not enough: even two injections of one-dimensional spaces into the same line in a two-dimensional space give a noninjective sum. The new theorem thus rules out any *individual* group rank bottleneck on every odd square, and identifies the missing cross-group independence exactly. It does not prove the global condition, even for k=1. A valid next step must prove joint ranks with actual shared pairs rather than treating the M_{j,G} as independent generic matrices. Prior Gale/cokernel perturbation and common-mark detector work in the ledger is relevant; no new general joint proof is claimed.
