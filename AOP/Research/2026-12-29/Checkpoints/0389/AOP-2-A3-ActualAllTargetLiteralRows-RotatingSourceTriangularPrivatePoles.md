# Global all-row target literal freedom from the true rotating source groups

30 December 2026 JST. Structural theorem for the actual a3 unequal mixed Fourier setting. It strengthens the earlier one-label target pure response to simultaneous ALL target labels, for fixed k,N and sufficiently many actual source groups, with explicit degree gate. It does not itself solve the remaining source-tied literal problem at gcd-small spacing.

## 1. Exact parameter choices and statement

Use the original actual mixed conic Gale charts and notation from `AOP-2-A3-Mixed-Gale-Actual-Pure-Diagonal-CrossChannel-FullSpark.md`, `AOP-2-A3-Both-Noninteger-Gale-UnequalFourierChains-Actual-UpperGates.md` and the global kernel/left freedom notes. In particular P=k+1, L=P+2, source label size ℓ0=2k+1, target label size ℓ1=2k+3, N-block short Fourier chains, common r-th root physical nodes, and z source groups. The global W-kernel has dimension m in its common left coefficients, with actual generic coordinate rows ℓ'_j.

Choose EVERY physical X group with its free label FIRST and then its adjacent pivot pairs in increasing circular order. Place all short source groups successively in one contiguous arc; all long target groups in the other arc, also consecutive. (No spatial locality between source-target pairs needed in the global W/left argument.) Hence the z source groups are rotations of one canonical contiguous block, with distinct complex rotation parameters a_j. Assume r>ℓ0+ℓ1.

Define explicit degree bounds
    B0=k(3P-1), B=(N+1)B0+P, D=ℓ1 B.
If
    z>=m ℓ1, z>=m(ℓ1-1)+D, z>D,
then at EVERY target H the map from its actual pure pair increments B_{H,j} to its entire ℓ1-by-m array of literal row changes is onto, on a common generic baseline-pole and kernel-coordinate open. Moreover if the earlier private-extra-pole budget z>=m(ℓ1+p) is satisfied for p channels, one can prescribe ALL these target literal row maps and independently those p extra left row forms, simultaneously (first set literal, then use its exact kernel for channels). This does not grant independent raw X perturbation per target label; it is derived from many actual pure pair directions.

## 2. Exact rational coefficient family for a rotating source

Fix a target with actual free node f and pivot pairs x,y, all consecutive in the stated orientation. Temporarily let the canonical short source block rotate by a complex variable a, so its free s=a s_ref and its pivot nodes are a times fixed roots. Avoid collisions with common baseline poles initially. Its F_s entries have numerator (s-x_s)(s-y_s), denominator three linear factors in a. Multiply each row by the common product of its 3P denominator factors. The resulting k-by-P polynomial matrix has entries degree<=3P-1. Use its signed maximal cofactors as the kernel vector ℓ_s(a) (row scalings are nonzero at all ordinary generic pole choices). Components have degree<=B0; no normalization by a possibly vanishing selected cofactor is needed. Wherever F_s full row rank, ℓ_s nonzero. Any other kernel representative only gives a common nonzero scalar on the resulting target coefficient column, immaterial to vector-matroid ranks.

For a fixed target pivot pair x,y put
    Q_{xy}(w;a)=Σ_{l=1}^P (ℓ_s(a))_l/[(x-ζ_l)(y-ζ_l)(w-ζ_l)].
The actual tied pure-channel formula from the earlier note gives at target pivot x the coefficient multiplying v_s(x):
    C_x(a)=(f-y)/(y-x) * [(f-x)Q_{xy}(f;a)/((s-x)Q_{xy}(s;a))-1],
and analogously y by switching x,y. At free f the coefficient is -1. The true Fourier inverse scalar from the short N-block chains is
    α(a;t)=Z(t) H_{s,N}(t^{-1})/r,
where with ω(d)=Σ_l ℓ_s(a)_l ζ_l^d/Z'(ζ_l), Λ=ω(L-1)/ω(0),
    H_{s,N}(X)=Σ_{l=0}^{N-1} Λ^l X^{(L-1)l} Σ_{d=0}^{L-1}ω(d)X^d
                 -Σ_{l=1}^{N-1} Λ^l ω(0)X^{(L-1)l}.
These are the exact retained overlap moments, not new polynomial choices. Define the ℓ1 row functions of source rotation
    c_x(a)=C_x(a) α(a;x), c_y(a)=C_y(a) α(a;y), c_f(a)=-α(a;f).
They are exactly the coefficients of ℓ'_source(F(t_i)) in actual target pure literal increments.

## 3. Triangular private poles, including rotated-block coincidences

We prove that these ℓ1 rational row functions of a are linearly independent for a generic COMMON baseline pole tuple ζ. Their behavior at rotations where the source free s equals a target pivot x is tested only as a rational-function limit, not used as an actual physical source-target collision.

At s=x the rotated source itself is still a genuine contiguous block with distinct nodes, free first, pivots afterward. At these finitely many rotations, choose common generic ζ so all source F ranks and actual ω(0) nonzero, and all relevant α(a;t_i) finite/nonzero. This follows from the earlier fixed-root private-source-pole proof of α nonzero for a contiguous source group, including when the tested physical label belongs to the source itself: choose the other pivot in that pair for the degeneration. The cofactor normalization is finite and nonzero as a vector at these actual distinct-source blocks. All baseline poles avoid the nodes.

For any target pair x,y containing this s=x, Q_{xy}(s;a) is nonzero generically at the collision. Indeed its rational function of a baseline pole z (before contraction by ℓ_s) is 1/[(x-z)^2(y-z)], with DOUBLE pole at source free x. Every source row function defining F_s has only SIMPLE poles at source nodes. Thus the new rational function is linearly independent of the k source row functions; their evaluations at P=k+1 generic distinct poles form an invertible square matrix. This last assertion follows by greedily choosing independent evaluations of the linearly independent rational functions, avoiding finite forbidden nodes. Hence the new row contracted with the cofactor kernel ℓ_s is nonzero. Also Q_{xy}(f;a) is nonzero generically at this collision: as a rational function of baseline pole z its row has a private pole at the EARLIER target free f, absent from the rotated source group (r>ℓ0+ℓ1 ensures no wrap back to that earlier node). Again it is independent of the source rows. Therefore c_x has a genuine simple pole at this rotation from the factor s-x, with nonzero α(a;x) and residue. The other members of its pair need not be used for independence.

Order the target pivots by increasing position after the free node. At rotation s=x, EVERY STRICTLY EARLIER pivot row is regular. To check this, its pivot pair includes an earlier node y0 absent from the rotated source block; if the pair also contains s, the double-pole argument applies as above. Otherwise the rational row Q_pair(s) has a private simple pole at y0, so independent of source rows and Q_pair(s) contracted with ℓ_s nonzero generic. Also for the earlier tested pivot its own factor s-y0 is nonzero. All other rational expressions/α finite at this rotation on the stated common pole open. Free row -α(a;f) is likewise regular there. Later pivot rows may have poles because their pair can coincide with one of the rotated source pairs; we make no false private-pole assertion for these later rows.

All the rank/denominator and nonzero-residue conditions just used for all targets and all their pivot collisions are finite intersections of nonempty opens in the same baseline pole space. Thus choose common generic poles. Suppose a linear combination of the ℓ1 rational row functions in a vanishes identically. Examine the collision at the LAST pivot: its own coefficient function has a pole, all earlier and free regular, so its linear-combination coefficient is zero. Descend to the previous pivot, with later coefficients already zero. This kills every pivot coefficient. The remaining free row function is nonzero (earlier α nonzero at generic actual source rotations), so its coefficient is zero. This proves independence. The argument explicitly allows partial source-target group overlap in the rational-function proof; no actual collision used in the final generic source groups.

## 4. Finite degree bound implies actual many-column rank

With fixed poles and target nodes, ω(d) has degree<=B0 in a. Clearing ω(0)^{N-1}, H_{s,N} has numerator degree<=N B0 and denominator degree<=(N-1)B0. Q_{xy}(s;a), with common denominator ∏_l(s-ζ_l), has numerator degree<=B0+P-1; Q_{xy}(f;a) has degree<=B0. Thus C_x and C_y each have numerator and denominator degree<=B0+P. Each c_i has numerator and denominator degree<=B=(N+1)B0+P, including the free row. A common denominator for any fixed linear combination of the ℓ1 row functions gives numerator degree<=D=ℓ1 B. By §3 any nontrivial constant linear combination has nonzero numerator and at most D distinct zeros.

Our z actual contiguous rotated source groups have distinct rotation parameters a_j (the group starts are distinct physical roots), none at forbidden target collisions. All their original denominators and all c component nonzero conditions hold on the established common baseline pole open (the earlier exact fixed-root pure coefficient proof). For any subset S of more than D actual source rotations, the column family c(a_j) for j∈S has full row rank ℓ1: otherwise a nontrivial row combination would have >D zeros. Every nonempty subset has rank at least1. This establishes a uniform actual vector-matroid bound without varying the fixed physical roots independently across coefficients.

## 5. Matroid union, actual generic left coordinate rows, and extra channels

For a fixed target the literal coefficient family is c(a_j)⊗ℓ'_j (the earlier exact all-label tensor coefficient formula), with ℓ'_j jointly generic by actual W-kernel Grassmann dominance, up to common GL(m). The rank is the m-fold union rank of the fixed vector matroid c, by the established generic determinant block assignment and Edmonds formula:
    R_m=min_{S⊆[z]}(z-|S|+m rank_c(S)).
For |S|>D the expression is >=mℓ1 by full row rank. For nonempty |S|<=D it is >=z-D+m>=mℓ1 by the second budget; empty subset gives z>=mℓ1. Thus R_m=mℓ1 exactly, the full literal coefficient space. Finitely many targets meet the common kernel-coordinate/pole opens. Actual ordinary η background fixed, each target's independent pure B_{H,j} can now add an arbitrary FULL array of target literal row forms, not just one label or one residue per group. This is the claimed all-row freedom.

If p extra channels are needed, the earlier private-source-pole matroid theorem applies with z>=m(ℓ1+p): on the KERNEL of precisely these full literal maps it can prescribe the p independent left-channel covectors at each target. Hence literal target array and extra left channels are jointly arbitrary, not a generic assumption discarding the tied physical coefficients. Each target uses its own actual source-target pair increments, shared poles remain jointly generic, and all original nonzero denominator opens retained.

## 6. Limits

This theorem is structural: source GROUP literal rows still share their single actual ℓ'_j, and gcd-small combined literal plus W derivative rank is not concluded. It is useful precisely because target labels are no longer tied by a group when the displayed degree/redundancy budget holds. The degree bound is conservative and depends on fixed k,N, so no uniform statement when those parameters grow beyond the available z. Physical source/target ordering here is the consecutive rotation block ordering, independent of Fourier chain ordering; it need not preserve earlier component-supergroup specialization hypotheses. No new full AOP claim.
