# G67-T: resolving the terminal ambiguity for distinct colors

This strengthens the split rule of G67-V/S. All its other target, dimension and single-donor conditions remain. A terminal label may now be wasted alone. There is also a joint sufficient condition for sources of residual dimension one sending one derivative to each of M distinct destinations with no waste.

**Waste.** If any label is wasted, put a wasted label last and order the others arbitrarily. No gap is required. In the selected minor at most one row can use an index M−1 variable. The descending-index coefficient proof stands. In the incidence proof there are only paths, since the final derivative is absent.

**Distinct colors.** For each exceptional source h with M=M_h≥3, d_h=1 and M distinct nonwaste destinations S_h, reserve B_h contained in S_h with at least two members. Require these B_h pairwise disjoint across exceptional sources. For g let I_g consist of g itself and its full-incoming sources. Require for each exceptional h

    sum_{j in union_{g in B_h} I_g} M_j ≥ C.                         (T)

It suffices to sum just the M_g for g in B_h. Targets already full from their removed ordinary and full-incoming slots can instead take waste. Condition (T) is a sufficient condition, not claimed necessary.

Assign the earliest M−|B_h| labels bijectively to S_h outside B_h once and for all. We will choose the remaining bijection, in particular the terminal pair, after the rank arguments. At each g in B_h, every other source's assigned rows are now fixed, since no other reserved set contains g. Work in its residual V_g tensor third quotient. Let H_g consist of all other assigned rows, including every ordinary row of h but excluding its one derivative to g. At the terminal indices put p=M−1, q=M. Write U_{gi} for the designated vector at index i from §4 of G67-V/S, with destination g. In particular U_{gp} uses just the j=q term, U_{gq} just the j=p term, and both are coefficients of s_{p,g}.

For **each** i the span of H_g and U_{gi} is generically the whole target. For i<M, the single-active incidence proof in §5 has only paths. For i=M it is the same local test as i=M−1 after exchanging the last two labels, since only the other terminal label's summand is used in either case. The normalization kernels in §2 do not depend on the slopes. This permutation is only a witness for this target, not a requirement to permute any other donor. The fixed-quotient and pooled proof thus applies. At K=2 the same statement follows from removal of the active slot and ordinary completion. These are finitely many opens on the same irreducible parameter space. At targets outside all reserved sets use the ordinary assigned-coefficient tests with their fixed choices.

If H_g already spans for some g in B_h, give g the final label and discard this derivative, using the waste argument; put any other reserved destination at the penultimate label. This does not change any other target's count. Otherwise H_g has codimension exactly one at every g in B_h. Denote its annihilator up to scalar by phi_g and consider the nonzero rational functions

    rho_g = phi_g(U_{gp}) / phi_g(U_{gq}).

The annihilator is rational by minors on a pivot chart; one may equivalently take the annihilator in V_g tensor the original third space after adjoining the full removed slots. Claim: these ratios are not all equal as rational functions.

Indeed hold everything except z_{hp} fixed at generic values. The removed third space Z_g spanned by all labels of I_g is independent of z_{hp} since g is a partial destination of h. Translation of z_{hp} by any element of Z_g preserves all these rows in the g quotient, so rho_g is invariant under those translations as a rational identity. On rescaling z_{hp} by a nonzero scalar, H_g is unchanged (its only row involving this third vector is the corresponding ordinary row), the numerator scales by that scalar, and the denominator does not. Hence rho_g is homogeneous of degree one in z_{hp}. If all ratios coincided the common function would be invariant under translations by the sum of the Z_g. By (T) and free generic third labels this sum is the whole C-space, contradicting nonzero degree-one homogeneity. This argument never assumes that arbitrary quotient matrices are independent after normalization.

Choose two reserved targets g,g' with unequal ratios and give them the final labels. Assign the remaining reserved colors arbitrarily to their remaining labels. For each such pair the desired assignment and its swap give a two-by-two determinant, up to a nonzero scalar,

    phi_g(U_{gp}) phi_{g'}(U_{g'q}) − phi_g(U_{gq}) phi_{g'}(U_{g'p}),

nonzero by the choice. To see the coefficient globally, keep at each terminal target a basis from H_g, and at every other target a basis from the assigned system (excluding wasted derivatives). In the true combined minor prescribe the product of the chosen leading variables with one copy of s_{p,g} and s_{p,g'} per exceptional pair. Only the last two rows of that source can supply these two factors. All earlier choices are forced by descending index. Modulo the selected unchanged rows the remaining terminal blocks are disjoint across sources, because the reserved sets are disjoint. Their determinant factors as the product of the displayed two-by-two determinants with the ordinary nonzero basis factors. When forming the coefficient, the unchanged rows here mean their forced assigned coefficients after descending-index extraction. Any wasted final derivative is absent. Thus the coefficient is nonzero. The argument then lifts to the original rank and integer grid as in G67-V/S.

This is a mathematical sufficient theorem. No conclusion about the existence of a packing satisfying (T), or about sources needing a split of dimension greater than one, is inferred.
