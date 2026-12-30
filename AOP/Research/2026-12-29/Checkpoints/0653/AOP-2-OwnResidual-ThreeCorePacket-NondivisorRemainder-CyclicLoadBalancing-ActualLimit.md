# Own residual 3-core packet: nondivisor owner remainder via cyclic load balancing and actual Loewner limit

30 December 2026 JST. PAPER theorem, no Lean. Further isolated supported-packet extension, NOT a full own residual/global mixed proof. As in the exact three-core packet reduction, h selected own columns share t earlier killed A directions, a−t=m+2, total original p=mk+ρ≥k, e=k−ρ−m≥0. All actual off-diagonal coefficient variables V_{i,l} with V_ii=0, h e dimensions, and Q rows a_j are as in audited preceding sources.

Let q,n≥1, h=qn+r, 1≤r<q, h≤e+1≤k. Assume

    r divides h,     s=h/r,
    g=gcd(q,r), Q0=q/g, R0=r/g, s≥Q0,
    E0=e+1−h, T=s(r−1)+E0,
    T ≥ Q0 [ Q0 + (r−1) ceil(s/Q0) ].              (G)

Then q actual additional radial probes on this h-column packet attain generic rank min(qk,h e). This permits genuine r NOT dividing q. The (G) width gate is sufficient, not necessary. Prior divisor-remainder theorem requires no such gate. The remaining q,r with r∤h, s<Q0 or too small E0 are not claimed.

## 1. True repeated-g Cauchy base and free unselected assignment

Reuse exact source AOP-2-OwnResidual-ThreeCorePacket-DivisorOwnerRemainders-GroupedCauchyPacking.md §§1–2, but r need not divide q. Partition h owners into s classes Γ of size r (possible r|h), unique nonzero g_Γ per class, all selected t_i distinct, selected Q rows a_i=e_i^*. Common actual probe factors e2, free U q×h. For every selected coordinate l in class Γ(l), its selected output j=l plus n−1 actual virtual rows with a_j=e_l^*, g_j=g_Γ, distinct nodes t_j, give square qn Cauchy stack on exactly the h−r=qn complementary owners; kill those variables, leave r−1 within class. For every unselected coordinate l>h assign any class Γ(l), n analogous virtual rows kill complementary qn, leave r variables in selected class. All determinants open and nonempty in SAME generic U (partition columns per square Cauchy witness), even if later U specialized in a separate rank model.

The M_Γ numbers of assigned unselected coordinates can be ANY nonnegative integers summing E0. Residual is a direct coordinate space: within class Γ each owner has t_Γ=r−1+M_Γ variables, across r selected coords excluding its own diagonal plus M_Γ assigned ext coords. Different classes' coordinate pools disjoint. Residual total rT, T=Σ tΓ=s(r−1)+E0. Earlier selected and added virtual rows have each q independent equations; additional base count h(n−1)+E0 n=n(e+1)−h. If only a prefix of base rows is available, it already proves row independence. Next assume all base rows supplied; need ideal residual rank at arbitrary number J of remaining virtual rows.

## 2. Exact integer cyclic weight balancing

Partition the q output row labels into Q0 blocks of size g. Index blocks by cyclic Z/Q0. For every offset a choose a row subset S_a consisting of R0 consecutive blocks (hence size r). Assign classes Γ to these patterns so every offset has at least one assigned class, possible s≥Q0. Choose multiplicities m_a balanced, positive, sum s, max ceil(s/Q0).

Want integer aggregated weights W_a=Σ_{Γ assigned a} t_Γ with W_a≥m_a(r−1), Σ W_a=T, such that all row-block loads

    L_b=Σ_{a:b∈S_a/g} W_a

differ by at most1. Choose any balanced nonnegative integer sequence L_b floor/ceil(R0 T/Q0), with sum R0 T. There is an integer W of sum T solving this cyclic convolution, as follows. The difference equation

    L_b−L_(b−1)=W_b−W_(b−R0)

is a single directed cycle in the W indices since gcd(Q0,R0)=1. Its RHS prescribed differences sum zero, so solve recursively starting at arbitrary integer 0. All W integer, range ≤Q0 because each difference in {−1,0,1}. The convolution minus desired L is constant integer c (difference zero); summing gives Q0 c=R0(Σ W−T), hence Q0 divides Σ W−T by coprimality. Add common integer (T−Σ W)/Q0 to all W. Now sum T, convolution has sum R0T and constant difference zero. The range bound preserved, so min W≥T/Q0−Q0. Gate (G) implies W_a≥m_a(r−1). Distribute W_a among its assigned classes with each integer t_Γ≥r−1 (arbitrary excess), and assign exactly MΓ=tΓ−(r−1) unselected coordinate labels to class Γ. This is possible since total MΓ=E0. This fixes a literal base stage and its residual coordinate-variable spaces, with exact balanced ideal row loads. Each q output row in block b has same load L_b; full q-row load sum g Σ_b L_b=rT.

## 3. Actual large-node limit realizes ideal coordinate allocation

For the residual-variable rank problem choose a special U^0: map r owners of each class Γ bijectively to coordinate unit columns corresponding to its assigned row subset S_a (size r). Different classes may share output rows; no restrictions on this SPECIAL U (base Cauchy ranks imposed separately below).

Choose J additional actual virtual rows, all g_j equal to a nonzero g_* distinct from every class value, and t_j=L τ_j with pairwise distinct nonzero τ_j and L→∞. Their t_j avoid all selected and base virtual nodes for sufficiently large L. Choose each a_j coefficient on a coordinate in class Γ to be the desired freely chosen coefficient times t_j/(g_Γ−g_*). In the literal Loewner ratio

    (g_Γ−g_*)/(t_j−t_i),

the product becomes t_j/(t_j−t_i)→1 for every owner i in that class. Thus the actual residual constraint matrix tends, at this special U^0, to the ideal matrix where each owner stream contributes its coefficient linear form only in its assigned output row. This is a true finite-parameter limit of the actual equations on the known residual variables; it neither changes the kernel coordinate count from the previous base nor postulates independent virtual matrix entries.

For a fixed output row u, exactly one owner from each class assigned u contributes its t_Γ variables (selected coordinates of its class excluding its diagonal, plus assigned extras). The corresponding coordinate pools for distinct classes disjoint, so the J×L_u ideal coefficient matrix in this output row can be chosen arbitrarily, independently within that model row. Thus its rank min(J,L_u) is a nonempty generic open in the freely chosen coefficient arrays over class pools. Different output rows may share a class's coefficient arrays, but each individual maximal row-matrix rank is a nonempty open in the SAME freely chosen arrays; finite intersection gives all ranks at once. Their image coordinates and variable owner slots disjoint between output rows, so total ideal rank Σ_u min(J,L_u). Balanced integer loads imply

    Σ_u min(J,L_u)=min(qJ,rT)

for every integer J≥0 (all loads floor/ceil(rT/q)). Thus a full expected residual rank minor is nonzero in this ideal limit, giving nonzero minor for finite large L at U^0.

## 4. Actual common U and complete expected packet rank

The preceding final rank determinant is on the **fixed coordinate residual space** of §1, independent of the actual choices of U whenever base Cauchy conditions hold. After choosing finite L and actual a coefficients for a nonzero final minor at special U^0, the same minor is a nonempty polynomial rank open in U (or in U and residual a parameters). The earlier true complement Cauchy ranks are also nonempty opens in SAME U as proved in preceding packet theorem; they do not require base success at U^0. Their intersection is nonempty, so at a true common U all base stages leave exactly the coordinate residual, and the actual final matrix on it has expected rank min(qJ,rT). This avoids a false claim that coordinate U is simultaneously base-generic.

If the available k−h virtual labels end during base stages, take a prefix of independent q-blocks there. Otherwise take J actual remaining rows (possibly zero) and use the preceding load-balanced witness; total rank is min(qk,h e) because residual count rT = h e −q(h+n(e+1)−h). Actual Q-full-rank and rows nonzero may be restored by rank openness on the WHOLE physical coefficient matrix in virtual a_j at fixed selected rows, as in prior proofs: maximal coefficient-matrix minor now established, Q-full-rank another nonempty rank open since k≥e+1, h selected coordinate rows independent. Thus a common rank-generic perturbation is a true physical packet witness, not a rank model with deficient Q. All actual factor t,g nonzero and distinct t can be retained.

This proves the declared nondivisor-r isolated theorem under (G). Main remaining issue is arbitrary r (including r∤h or too few classes to cover all cyclic outputs), unequal prior advance counts, and genuine full global own/exterior joint connection. No all-rank/format claim beyond precise local support.
