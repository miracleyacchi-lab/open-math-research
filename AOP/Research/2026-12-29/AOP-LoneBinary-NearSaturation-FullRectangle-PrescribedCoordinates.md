# Near-saturation rectangle projection with fixed coordinate supports, including outside axes

Standalone exact extension of AOP-LoneBinary-NearSaturation-FullRectangleProjection.md for the narrow tiny-high sparse-support complement witnesses.

Let fixed high h actual owners at independent coordinate pairs a_i,b_i with distinct binary lines u_i, affine tangent sum T, dimensions (2,a,b). Put A=A_H⊕A_o, B=B_H⊕B_o, s_A=a−h,s_B=b−h. Prescribe arbitrary subsets of coordinate basis vectors in A_H,A_o,B_H,B_o, of cardinalities f_A,t_A,f_B,t_B respectively (some zero). We seek h-dimensional actual rectangle subspaces A',B' containing ALL these prescribed axes and projecting onto V/T. Sufficient conditions
  h−f_A≥2 s_A, h−f_B≥2 s_B
(and of course t_A≤s_A,t_B≤s_B).
These automatically imply h−f_A≥2t_A etc. In particular when all prescribed supports o(h), s_A,s_B=o(h), the construction works even with forced pure outside axes.

Proof. Fix T conormal description as in previous lemma:
  F(x,b_j)=X_j(x)ℓ_j,  x∈A_o;
  F(a_i,y)=Y_i(y)ℓ_i,  y∈B_o;
  F(a_i,b_j)=0; F(x,y)=Z(x,y)∈U*.
The ℓ_i are pairwise distinct binary covector lines.

Construct A' containing the t_A prescribed outside basis vectors. Among h high indices NOT prescribed choose t_A disjoint pairs (2t_A indices), include the sum a_i+a_i' for each such pair. Include every remaining high singleton as a_i+φ_i, with φ_i=0 for all prescribed high singleton axes. Among unprescribed singletons there are at least h−f_A−2t_A≥2(s_A−t_A); assign TWO copies of each nonprescribed outside basis direction to distinct such φ_i, all remaining φ_i=0. These t_A outside + t_A paired sums + h−2t_A singleton graphs give exactly h independent vectors: their high-coordinate projections groups disjoint nonzero, and the pure outside directions independent. They include every prescribed coordinate axis. Similarly build B' with t_B disjoint high pairs, singleton graphs ψ_j two copies of every missing outside B basis, and t_B prescribed pure outside directions. This is an admissible actual h×h rectangle.

Suppose F additionally annihilates its full binary rectangle. For singleton graph i,i' with equal φ, evaluate against ANY vector of B' of either singleton graph b_j+ψ_j or pure prescribed outside basis y. Subtraction cancels X and Z terms (or Z alone for pure outside), giving
  Y_i(ψ_j)ℓ_i=Y_i'(ψ_j)ℓ_i'
or analogous y; distinct lines force zero. These ψ_j plus pure y span B_o, so Y_i=Y_i'=0. Singleton φ_i=0 gives Y_i=0 directly by evaluating against those vectors. Thus ALL singleton Y_i zero. Similarly all singleton X_j vanish by paired ψ_j or singleton zero and evaluating against graph/single pure outside A. Now evaluating singleton graph pairs, or pure outside A/B directions paired with singleton graphs, or both pure outside, kills every component of Z, because their φ and ψ together with prescribed outside basis span both outer spaces. The only remaining high indices are disjoint paired sums. Evaluate F against (a_i+a_i') and a B singleton graph or prescribed outside y: high-high zero, gives (Y_i(ψ)ℓ_i+Y_i'(ψ)ℓ_i')=0, with all outside directions available; distinct lines imply both Y zero. Similarly paired B sums against A singleton/pure outside kill all remaining X_j. Hence F=0. This proves full projection by explicit witness. The rank property is nonempty open in the irreducible product of Grassmannians of h-subspaces containing the prescribed spans; thus generic such actual rectangles project onto V/T.

The proof allows arbitrary further forced factor vectors whose SUPPORT lies in the prescribed coordinate axes, since containing the latter suffices. A family of already forced owner A/B vectors that is linearly independent separately remains completable to true independent h-bases in these rectangles. One may choose remaining actual simple marks in the rectangles with independent projected images and intersect this independent-owner open. No arbitrary dependent forced label projection asserted; all forced labels' independence must be proved separately.