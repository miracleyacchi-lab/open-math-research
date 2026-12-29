# Deeply balanced perfect heterogeneous aspect families by monotonic far-rank sandwich

Extension of AOP-Deeply-Balanced-Perfect-NearEqual-Relaxed-Triple.md. Uses primary Abo–Ottaviani–Peterson Theorem 5.2 (arXiv:math/0607191, PDF p23) only on equal-factor formats of smaller factor count, then actual rank monotonicity. Gives explicit fixed heterogeneous aspect ratios and infinite scale n, including four-factor nearly comparable dims, no coordinate packet width. Independent audit requested.

## 1. Rank monotonicity proof

For generic tangent span INDEPENDENCE (subabundant), enlarging affine factor dimensions preserves it. Indeed embed an actual independent-tangent witness into larger factor spaces, enlarge one factor at a time. New derivative columns occupy new coordinate slices of that factor, with coefficient vectors pure products of all OTHER factors at r marked points. These r vectors independent because any relation among them, tensored by a fixed nonzero vector of old factor, would be a relation among the r old affine tangent spaces (each contains full variation in that factor), contrary direct sum. Thus new tangent columns independent slice-by-slice, disjoint from old ambient, repeat. Expected count rank preserved in enlarged shape. No generic arbitrary coordinate claim; actual witness.

For generic tangent FULL SPAN (superabundant), decreasing factor dimensions preserves it. Apply surjective factor projections to an actual full-span witness in larger ambient, choosing projections so all finitely many mark images nonzero (generic maps). The tensor-product projection surjective, old tangent images contained in actual tangents at projected pure marks (indeed derivative product formula), so target smaller tangent span full. These give monotonicity in respective signs.

AOP primary theorem: for equal affine size b in m≥3 factors (projective each b−1), x=b^m/[m(b−1)+1], s0=floor x, δ=s0 mod b. All ranks ≤s0−δ expected independent tangent, all ranks ≥s0−δ+b full. Thus far-safe sufficient rank ≤x−b for sub and ≥x+b for super.

## 2. Heterogeneous fixed slopes and perfect equal rounding

Choose m≥3, fixed positive ODD integers α_1,...,α_m. Define
 p=min α, q_max=max α, P=product α, A=sum α.
Choose odd positive integer c satisfying strict inequalities
 m P/(2 p^{m−1}) < c < m P/q_max^{m−1}.
These possible in positive real scale iff (q_max/p)^{m−1}<2; after scaling all slopes by a common odd integer, interval length grows linearly, so odd integer c exists for sufficiently large scale (when strict ratio holds). For equal slopes α=1 this recovers any odd c with m/2<c<m. Lower bound implies 2c>A because P/p^{m−1}=p product(α_i/p)≥p max(α_i/p)≥A/m, hence strict.

Let n odd divisible c, chosen sufficiently large below. Actual base affine dimensions a_i=α_i n. Then
 N=P n^m,
 S=A n−m even,
 T=P n^{m−1}/c odd integer,
 d=2N/T−S=(2c−A)n+m positive even,
 k=(T−1)/2,
 r=T d/2, q=N−r=T S/2=kS+S/2.
Perfect expected rank r, equal high/low rounding defect S/2. Base min dim p n, max q_max n. Last d same linear scale n (fixed aspect), can be any sorted position; designation as last is just notation. Balanced d≤N−S since T≥2 (n≥c odd etc). h=(T−2)S/2 huge, no wide-last packet gate.

## 3. Exact sufficient n inequalities for base far-rank inputs

Define positive gaps
 ε_1 = p^{m−1}/m − P/(2c)>0,
 ε_2 = P/c − q_max^{m−1}/m>0,
 C = 2(m−1) q_max^{m−2}/m².
Pick n≥2 odd divisible c satisfying
 ε_1 n^{m−2} ≥ p+1,
 n ≥ 2 C/ε_2,
 (ε_2/2) n^{m−2} ≥ q_max+1.
Such n exist to infinity since m≥3, constants positive.

For equal smaller base size p n, x_min=(p n)^m/[m p n−m+1]≥(p^{m−1}/m)n^{m−1}. Desired k+1=P n^{m−1}/(2c)+1/2, difference
 x_min−(k+1)≥ε_1 n^{m−1}−1/2≥p n.
Thus actual base k+1 tangent spaces independent via AOP Theorem5.2 on smaller equal format, then sub monotonicity above to heterogeneous base.

For equal larger size q_max n, x_max=(q_max n)^m/[m q_max n−m+1]. For n≥2 denominator≥m q_max n/2, so exact subtraction yields
 x_max − (q_max^{m−1}/m)n^{m−1}
 = q_max^{m−1}n^{m−1}(m−1)/[m(m q_max n−m+1)]
 ≤ C n^{m−2}.
Desired 2k=P n^{m−1}/c−1, gap
 2k−x_max ≥ ε_2 n^{m−1}−C n^{m−2}−1 ≥ (ε_2/2)n^{m−1}−1 ≥ q_max n.
Hence AOP on larger equal format full at 2k, and super monotonic projection yields actual heterogeneous base full tangent rank at 2k. No unsolved base critical rank assumed, exact theorem thresholds and projective/vector conversion.

## 4. Remaining relaxed triple conditions explicit

Initial A+B direct after T own marked radials needs S+2T≤T d, sufficient
 (P/c)(2c−A)n^{m−1} ≥ A
 because T(d−2)≥(P/c)(2c−A)n^m and S≤A n.
Partition maximum B=p n+(P/p)n^{m−1}−2. Let R0=P(2c−A)/(2c)>0. r≥R0 n^m; since p n≤p n^{m−1}, sufficient
 R0 n ≥ P/p+p
 for r≥B. Also r≥T as d≥2. Include these two further explicit lower gates on n (both eventually). All relaxed pure triple/equal-rounding matching hypotheses from prior note now satisfied. Genuine single-edge invertible maps between equal high/low groups, disjoint matching finite Schur full perfect rank, all smaller and larger secants expected. Thus infinite complete fixed-aspect heterogeneous balanced formats a_i=α_i n,last d=(2c−A)n+m.

Equal slopes p=q_max=1: any m≥3 and odd c in (m/2,m) works with odd n divisible c and same explicit eventual bounds. This generalizes prior m=4s+1,c=(m+1)/2 near-equal family. For m=3 no such odd c strict interval, but heterogeneous slopes can yield four-factor families.

Concrete FOUR-factor nearly comparable example choose m3, α=(9,9,11), P=891,p9,q_max11,A29, c19 odd. Lower endpoint mP/(2p²)=16.5, upper=2673/121≈22.09, valid. Odd n divisible19 large satisfies explicit gates; complete affine formats
 (9 n,9 n,11 n,9 n+3).
All four dimensions comparable (max/min→11/9), perfect integer r= (891 n²/19)(9 n+3)/2, huge k but no coordinate packet width. Base ranks k+1 sub and2k super verified from smaller/larger equal AOP theorem as above; no dependence on unsolved Friedland 3-factor base. No priority claim vs other literature, not all heterogeneous ratios, not nonperfect or unequal rounding.
