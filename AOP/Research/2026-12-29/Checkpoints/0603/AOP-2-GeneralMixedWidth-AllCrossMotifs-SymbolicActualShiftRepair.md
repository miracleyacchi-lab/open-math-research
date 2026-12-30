# ALL arbitrary-width cross-grid motifs: symbolic actual shift repair

30 December 2026 JST. This proves the Cross m hypothesis of AOP-2-GeneralMixedWidth-FiniteCoreMotifReduction-And-ExactFinalSubspacePackets.md for every k>=3 and m>=k-1 (in particular all required k<=m<=2k-1), without finite minors or arbitrary independent mixed equations. The own-core motifs remain a separate obligation. No all-width mixed theorem yet, no Lean.

## 1. Cross-grid cell array and baseline residual

Let row middle labels y_1,...,y_k linearly independent in C^k, choose basis y_i=e_i. Column middle labels z_1,...,z_m generic C^k vectors. On actual k×m Cartesian grid, unknown cell T_{i,j}∈(C^k)^* annihilates y_i and z_j, dimension k-2. Write a_{s,j}∈C^k for the vector of row coordinates of middle component s in column j (as dual evaluation on the row-factor C^k). The exact cell constraints:
    (a_{s,j})_s=0                     for every s,j,
    sum_s z_(j,s) a_(s,j)=0            for every j.
A physical external pure evaluation x⊗w imposes k rows
    sum_j w_j a_(s,j)(x)=0             for every s.
Choose m(k-2) actual external tests at baseline: per column j, x_(j,l)⊗f_j for l=1,...,k-2, x_(j,l) independent generic in row factor C^k. Let Q_j=ann span_l x_(j,l), a generic 2-plane in row dual. Then a_(s,j) belongs to Q_j intersect coordinate hyperplane s, a line with nonzero generator ell_(s,j). Choose generic Q_j so all such lines well-defined and any two nonproportional (its projections to any two row coordinates full). Thus set a_(s,j)=u_(s,j) ell_(s,j). Column constraint is rank2 in k u scalars since z_j generic all coordinates nonzero and lines span Q_j. The true baseline residual has k-2 scalar parameters per column.

## 2. Actual pure shift and divided constraints

Index columns cyclically mod m. For each source label (j,l), l=1,...,k-2, choose target j'=j+l mod m. These targets distinct, non-own, because m>=k-1. Each target has k-2 incoming labels from distinct source columns. Replace its actual external vector f_j by f_j+epsilon f_j', leaving x unchanged. At any finite epsilon, actual external evaluation requires
    a_(s,j)(x_(j,l)) + epsilon a_(s,j')(x_(j,l))=0   for all s.
Multiply these k equations by z_(j,s) and sum. The first term exactly zero by the ACTUAL column-j constraint sum_s z_(j,s)a_(s,j)=0. Hence for epsilon nonzero the divided row
    sum_s z_(j,s) a_(s,j')(x_(j,l))=0
lies in the same genuine linear equation span (plus the exact cell constraints). It is finite, independent of epsilon. Append these scalar rows to the actual equations, then at epsilon=0 on baseline target u scalars they read
    sum_s z_(j,s) ell_(s,j')(x_(j,l)) u_(s,j')=0.      (1)
Each hits one target only. No arbitrary perturbation matrix; every row was a true weighted sum of actual external tests and a true column-label annihilation.

## 3. Per-target full rank with shared actual parameters

Fix one target j', its Q_j', nonzero line generators ell_(s,j'), and its own z_j' generic, so residual subspace dim k-2 fixed. There are k-2 incoming labels, from distinct source columns j. For this target each selected incoming x_(j,l) is free independent actual external vector within its own source tuple parameters, and can avoid all ell_(s,j') zero hyperplanes. Complete the other source x labels to independent (k-2)-tuple; this does not constrain the fixed target. Then the coefficient vector in (1) is arbitrary as z_j varies, since diagonal ell_s(x) all nonzero. Distinct source j give independently variable z_j; they need not satisfy a different fixed target's rank conditions during this local witness. Choose them giving independent k-2 restrictions on this fixed target residual subspace. This is a nonempty rank open on actual global x,z parameter product (on rational kernel-line charts). Generic source z also all entries nonzero; Q source generic, etc. Intersect its open with all other targets' separately nonempty rank opens; irreducibility ensures a common actual tuple. If desired impose any k-subset independent middle labels among row basis and col labels (finite nonempty open), no effect. This proof does not assume simultaneous freely prescribable coefficients on every target, only per-target nonempty open with distinct incoming sources, then common genericity.

At epsilon0 the appended rows have independent full rank k-2 on each target's residual, so augmented kernel zero. A full rank minor of this augmented linear system persists for finite small nonzero epsilon, where appended rows are actual linear combinations of genuine cell and external constraints. Thus the m(k-2) physical external tests have full rank on the cell array: domain k m(k-2), exactly k equations per test, all independent collectively. This proves the Cross m motif for all k>=3,m>=k-1 in characteristic zero. The argument includes m=k-1 (all other columns are incoming) and k=3. No unknown geometric invariants or finite seed. Generic middle y,z labels as above (row basis by GL) meet true rank opens.

The own-core motif with same middle labels on rows/cols is different because its diagonal cells are zero and row-label constraints share z_j. It remains separately analyzed; this proof alone does not solve core or all k.
