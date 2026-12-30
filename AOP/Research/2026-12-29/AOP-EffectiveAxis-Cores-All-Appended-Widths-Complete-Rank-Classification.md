# Complete all appended widths and all secant ranks for effective-axis growing cores
30 December 2026 JST. New short synthesis of independently accepted AOP-Arbitrary-Dimension-Correction-Block-Exponential-Consecutive-Residue-Band-20261230.md (written independent audit AOP-ArbitraryDimensions-CorrectionBlock-ExponentialConsecutiveResidues-Independent-Audit-20261230.md) and AOP-Grouped-HighK-Automatic-Partition-ThreeHalvesSharperGate.md (audit AOP-AutomaticPartition-GroupedHighK-ThreeHalvesGate-Independent-Audit-20261230.md). This closes the previously stated central-width gap between those two theorems ENTIRELY for their common effective-axis family. No arbitrary core outside growth claim, no Lean claim. Includes standard elementary unbalanced rank formula and trivial-width treatment.

## 1. Statement
Let a family of genuine original Segre cores X have vector dims a_i≥2, ambient N=∏a_i, projective D=Σ(a_i−1), A=max_i(a_i−1). Suppose D→∞ and
   D/[A²(1+log₂ D)²] → ∞ .
Then for every sufficiently large core in this family and EVERY integer appended vector width c≥1, the actual dimension of EVERY secant rank is fully determined:
* For c≤N−D+1: expected affine tangent rank min(Nc,r(D+c)) for all integers r≥1.
* For c>N−D+1: expected rank except the exact known unbalanced interval N−D<r<min(N,c), where actual affine tangent rank r(N+c−r) (projective dimension subtract1 for r≥1). In fact the same piecewise unbalanced formula works for all c≥N−D.
This is complete rank classification for arbitrary appended width, not merely exponential near-end balanced strip. It applies to all original dimensions bounded by ANY fixed A+1 and original factor count→∞, and to growing A satisfying stated effective-axis guard. It permits arbitrarily huge appended dimension c independently of growth of original axes. No inference to the full AOP conjecture for original cores violating the guard; the eventual threshold depends on family. Both exact dependencies audited, parent review of synthesis requested.

## 2. Every central/balanced c≥3 covered by overlap
Set E=D/A. The growth assumption implies log₂D=o(E), and actual original factor count m≥E→∞. N≥2^m≥2^E, hence N≫D^K for every fixed K. Fix e.g. γ=1/64 (any constant0<γ<1/32 eligible), T_D=floor(2^(γE)); then 1+T_D≥2^(γE)≫D. Actual consecutive residue theorem establishes EVERY rank for each integer
   ceil(N/(1+T_D)−D) ≤ c ≤ N−D.
This is actual both adjacent criticals, not just fixed ranks (prior audit).

For 3≤c with c≤N/(1.5D)−D, choose actual last d=c in automatic partition high-k theorem. Base S=D,N as above. X_arith=N/(D+c)≥1.5D exactly. Gap G=N(c−1)/[(D+c)(D+1)] is increasing in c for c≥3 (derivative proportional D+1>0); minimum c3 =2N/[(D+3)(D+1)]. Since N≫D³ this eventually ≥D+3+1/3, therefore ≥D+3+1/c. All other high-k gates actual base m≥3,D≥5 true eventually. Thus every such c has actual expected all ranks by sharp A′ theorem, no min-axis/partition/remainder premise.

The two c ranges overlap for all sufficiently large cores because 1+T_D≫1.5D, so N/(1+T_D)−D < N/(1.5D)−D, with difference tending∞ (N≫D^K and T_D≫D). Taking ceilings/floors leaves no integer gap. Their union EXACTLY covers every integer3≤c≤N−D. This is central-width closure for this effective-axis family, not a numerical coverage percentage. No new geometric hypothesis consumed.

## 3. Small appended width
For c=2 (and c=1, a trivial factor may simply be removed), if original core contains any nonbinary actual factor d0≥3, choose THAT factor as last. The remaining true base factors are all others and c (omit c1 trivial), of ambient N'=(N/d0)c and projective S'=D−(d0−1)+(c−1). Since d0≤A+1≤D+1, N'≫D^K for every fixed K, S'≤D+1 and grows (original count→∞). X=N'/(S'+d0)≫D ⇒X≥1.5S'. G=X(d0−1)/(S'+1)≫D ⇒G≥S'+3+1/d0. Thus same exact high-k theorem applies after actual factor permutation. If all original axes binary, then c2 yields all binary format of m+1 factors, c1 of m, both ≥5 eventually. Use primary Catalisano–Geramita–Gimigliano, arXiv:0809.1701v1, Theorem4.1 PDF p18 lines1692–1703, independently verified: all r expected for n≥3 binary factors except n4,r3 (not here). Direct citation only for this already-known boundary. Hence no small appended-width hole.

## 4. All larger/unbalanced c: elementary actual tangent calculation
This paragraph needs no growth assumption except D<N (true for nontrivial product) and c≥N−D. For any r≤N, generic actual r core radials independent (pure products span actual ambient). At any designated actual core mark, its affine tangent dim D+1; after quotient by all r radial lines, its true reduced tangent rank min(D,N−r) by generic pure completion: start own affine tangent, add other r−1 independent true generic pure vectors until dimension min(N,D+r) (each fixed subspace rank-open); subtract r radial dims. Same at all finitely many marks on generic actual tuple. Let Q dimension N−r, last vectors generic rank min(r,c). At full product tangent sum, restoring r radial fibers contributes r c, remaining weighted reduced core tangent directions U_i⊗z_i in Q⊗C^c.

If r≤N−D, all dim U_i=D and c≥N−D≥r, generic actual z_i independent. Hence rank r c+rD, expected lower (rD≤(N−r)c because N−r≥D,c≥r). If N−D<r≤N, every U_i=Q (true full projected tangent), so reduced span Q⊗span(z_i), rank exactly
   r c+(N−r)min(r,c).
For r<N,c this is r(N+c−r); if r≥c or r=N it is Nc. For r>N, r true radials span full core, fill Nc directly. Thus exact actual affine rank for any c≥N−D:
   r≤N−D: r(D+c);
   N−D<r<min(N,c): r(N+c−r);
   r>N−D and r≥min(N,c): Nc.
Check endpoint r=N−D compatible with both expressions. At middle strict interval, rank smaller than expected r(D+c) because N−r<D, and smaller than Nc because (N−r)(c−r)>0, so exactly defective. Else ranks expected (fill sign at r≥min(N,c): if c≤N then c≥N−D ⇒ c(D+c)≥Nc; if N≤c then N(D+c)≥Nc). For c=N−D or N−D+1 middle contains no integer, hence all ranks expected; for c>N−D+1 can have exact usual unbalanced defects. This matches known primary Abo–Ottaviani–Peterson arXiv:math/0607191, Theorem4.4 PDF p19 lines1329–1364, subabundant threshold N−D and generic rank min(c,N), independently opened. We gave actual direct dimensions no external theorem needed. Projective secant dimension affine tangent rank−1 by Terracini; r≥1.

## 5. Scope
Together §§2–4 prove all dimensions of all secants for EVERY appended c≥1 on any sufficiently large effective-axis core satisfying D/[A²(1+log₂D)²]→∞. No gap in appended widths or ranks, no percentage of general AOP. For example arbitrary long original factor lists with each size in any fixed finite set {2,…,A+1}, plus one arbitrary last (even enormous) dimension, completely classified eventually. Some families with huge several original dimensions violate guard; this theorem does not cover them automatically. Parent independent review requested.