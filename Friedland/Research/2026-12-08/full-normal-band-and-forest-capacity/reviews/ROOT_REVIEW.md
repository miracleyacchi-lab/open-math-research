# Root mathematical review and scope

2026-12-08 JST. This review concerns the new proofs and their specified interfaces.
It is not an independent reproof of the full historical archive or a Lean certificate.

## Reviewed frozen statements

- normal/PROOF.md: 84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8.
- normal/SHARP_FIXED_NORMAL_IMAGE.md: 7b0eee2a46fd26bbbbeff7180930580fda3d9695f81a13430dc4a4d203448466.
- forest/FOREST_CLUSTER_CAPACITY.md: 9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6.
- forest/CONCENTRATED_DEMAND_SCOPE.md: 0f997e078094e37a27d972363ca700485551a698a49221ed33dab4ae5a16ad84.

The supplementary image formula was proposed by root and then written and checked by
uniform_proof. Its independent final-manuscript reviewer was literature; root review is
not represented as independence from its own proposed argument.

## Normal map and fixed-factor map

The two maps have distinct targets: the actual normal map goes from Gr(k,B) to Gr(q,A*),
whereas the auxiliary fixed-factor map goes to Gr(q,V tensor E). Their image dimensions
are not interchangeable.

For the auxiliary map the q products form a basis on its nonempty rank-q domain.
Thus the differential images of different projective input factors are disjoint column
summands in Hom(S,T/S). Each has rank u-dim(S intersection F_alpha), proving the exact
differential formula. The low-band slot construction has capacity
w+(u-1)(w-1)=u(w-1)+1. The high-band construction has c deficient slots and u-c full
slots, giving the dimension u-c. The different witnesses for different alpha are not
assumed to be one tuple; irreducibility supplies their simultaneous nonempty open
intersection. The projective reconstruction and wedge-open description correctly handle
q=1, u=1, c=0 and c=u-1.

For the main theorem, Lemma 2 uses ONE fixed quotient L. The first min(pc,wd)
constraints are independent after restriction to V tensor D, by the full-spark columns
of E* -> D*. If min(pc,wd)=pc there are no remaining equations; if it equals wd, the
restriction is already full. Thus remaining equations cannot invalidate the rank
equality. The dimension is pq-wd+min(pc,wd)=min(pq,wk).
Each root's equations use distinct local coordinates, so its kernel has exactly
dimension q. The c=0 and k>=pu cases are included.

The product dominance of the fixed-ell maps pulls back the rank-open condition for
this fixed L. The images U_j=L(E_j) need not be independent or retain dimension u.
The zero-sum lift realization requires only dim U_j<=w-1, so no extra hypothesis is
introduced when k<u. The q parameters m_alpha,j are independently free while ell is
shared. A nonzero actual differential minor yields generic FIXED pair factors and y*
by taking a nonzero coefficient in the Grassmann chart variables after clearing
denominators. Characteristic zero gives image dimension from generic differential rank.

The earlier gcd theorem includes w<=q<=w(w-2)+1; the new strip starts at the next
integer. Its union is exactly w<=q<=w(w-1). At w=2 the new strip contains q=2.
The pre-existing min(p,q)<=w-1 and high-q source-full cases are explicitly inherited.

## Forest capacity and concentrated-demand scope

The retained balances are 2 max k<=t and 2 max binom(k,2)<=C. At fixed s, a smoothing
exchange strictly lowers cost until the sizes differ by at most one. For the balanced
partition with positive remainder, the second balance is precisely
(s-2)(q-1)+2u>=4. For s>=3 the only failures are P=1 and (t,s)=(7,3).
The equal-two-cluster condition and exceptional repair (3,3,1) are correct.

The integer quadratic identity excludes all s<s0. Its interval for s0 ensures that
either the balanced quotient is z or the maximum cluster is <=z, giving cost<=budget.
After imposing s>=2+(t mod 2), the two listed corrections exhaust the exclusions.
t=2,3 and budgets 0,1 return P=0, using actual singleton labels.

The new formula eliminates cluster shapes for fixed donor counts. It does not optimize
all donor counts or all receiver choices simultaneously. Its nonconcentrated-demand
iff uses sum M_star>=sum P_star/2 and the actual retained forest transfer. In the
concentrated case M_star is the capacity of the displayed P-maximizing choice only.
The t7 example proves why failure of that choice is not a nonexistence theorem.
The separate parity cost is used only BEFORE balance constraints; the exact examples
in the scope note show why it is insufficient for a full Pareto formula.

## Verification boundaries

Root replayed the bounded exact forest verifier successfully. The new controls compare
the literal normalized annihilator solve to the independently derived normal rows.
They check the actual-factor interface, not a fictitious generic matrix.
No finite check is used to prove the unbounded parameter range.

The proof dependencies and latest changed-source identities are recorded separately.
The previous indexed archive integrity result is retained at its recorded baseline;
it is not upgraded to an archive-wide mathematical certification.

The original square critical parent remains open. A maximal image dimension for one
normal map, an integral cut solution, or the donor supply inequality alone does not
establish simultaneous full actual tangent rank for every allowed format.
