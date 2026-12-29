# Odd final widths at low gap: conditional dual-partition residue scopes

This is a conditional addendum to the odd dual axial/corner and low-gap base-supply theorems. Consume only after their independent audits. It records exact subsets of odd-width lower/upper, not a universal odd-W theorem.

Let W odd product as in the dual theorem (M=2q+1, >=3 factors), w=sum(d_i-1), low gap 0<=delta<=w-2, d=w-1-delta, C=delta+w-1, h=M d/4. For odd a=2t+1 sufficiently large (small correction hC/(2a+C)<1/4), define L_o=ceil(h-1/2). Then true lower is M t+q-L_o, upper one more. This follows by taking floor/ceil of M t+q+1/2-h+positive correction. In particular L_o=h if h integer, floor(h) for h frac1/4 or1/2, ceil(h) for frac3/4.

## Base assumptions and exact mixed counts

Split the even part v=a-1=2t into L_o balanced EVEN blocks n_i, and the remaining A singleton. In each even block put M n_i/2-1 full points. For lower put q full points in singleton; for upper put q+1. Totals are exactly the critical ranks. For a given even block, outside fiber count is M(v-n_i)/2+q-L_o+1 for lower, one larger for upper.

The desired local B dimension a+delta is reached from base b=n_i+w-1 by u=a-n_i-d new B coordinates.
- If d even, u is odd. First enlarge B by one and add q+1 A-fibers (preserves full at zero and increases excess n_i/2-1, as the underfilled old mark projection to W/U of dim q is onto). Then paired B+2 extensions with M A-fibers.
- If d odd, u is even; use only paired B+2 with M A-fibers.
Consequently the required base alpha0 for LOWER at r=M n_i/2-1,beta=0 is
 alpha0=M d/2-L_o (d even), or alpha0=(M d+1)/2-L_o (d odd).
For UPPER add one to these alpha values. These formulas follow by subtracting the exact increments q+1 (if present) and M per pair from the outside fiber count above.

For each sign assume the actual mixed full base at gap w-1 is supplied for all sufficiently large even n_i with positive excess. This follows from its respective one exact seed with n0/2>=M-1, excess e(n0)>=2, alpha0>2, dual corner capacity, and then audited dual corner transfer; or directly from the stated true-three-factor H-coordinate supply if alpha0>=w_H+3 and its hypotheses hold. No lower/upper base is assumed to follow merely from the other sign if its alpha differs; deleting one A-fiber from a full upper seed need not retain full.

Every paired axial step uses the audited transition: full e>=2 -> full reducing e by2; e=2 reaches exact independent perfect, e=1 gives independent codim1; then already independent states remain independent (codim increases2). B+1 first when needed only increases full excess. Thus the local final sign of the column count genuinely determines independent/full in these base-supply scopes.

## Lower residue calculation

Final expected room for an even block is
 rho_i=(L_o+1/2-2h)n_i+a+C.
As coefficient is negative in this large h regime, use largest n_i. Write v/2=L_o p+s, 0<=s<L_o. If s=0, minimum room is [4(L_o-h)+1]p+1+C. If s>0, it is
 [4(L_o-h)+1]p+2s+1+C+2(L_o+1/2-2h).
The leading bracket for h frac0,1/4,1/2,3/4 is respectively 1,0,-1,2. Hence for h frac0 or3/4 all sufficiently large odd widths have nonnegative room and independent mixed even-block children. For frac1/4, L_o=h-1/4 and the minimum is 1+C when s=0, or 2s+1+C-2L_o for s>0. Thus that residue class also works wherever this explicit bound is nonnegative. No unconditional closure for its failed residues or for frac1/2.

## Upper residue calculation

For upper the final expected EXCESS in an even block is
 e_i=(2h-L_o+1/2)n_i-a-C.
Use smallest n_i=2p. Minimum excess is
 [4(h-L_o)+1]p-2s-1-C.
The leading bracket for h frac0,1/4,1/2,3/4 is respectively 1,2,3,0. Thus the dual mixed children all fill for all sufficiently large odd a in frac0,1/4,1/2. For frac3/4 the minimum excess is negative, and this partition does not prove upper.

## Singleton and simultaneous parent rank

For a sufficiently large odd a the B dimension b=a+delta satisfies b>=q+1. The q+1 full tangents of W x B are independent by placing them at distinct B coordinates, each local W tangent of dim w+1 plus q other actual W radials fits dim M since q>=w for >=2 odd factors. This gives q pure tangent independence by deletion. Singleton lower child at q full points and R_lower-q outside radial lines has positive room of order a/2; choose those pure radial labels independently. Singleton upper child at q+1 full and R_upper-(q+1) radials has surplus of order a/2, so choose enough pure radials to fill. Both are nonempty opens in actual parent tuples. All even-block rank-opens and singleton rank-open meet; direct A slice decomposition yields respective true lower/upper in exactly the ranges above.

This supplies both critical ranks at all sufficiently large odd widths when h is integral (assuming both exact base supplies), and in frac1/4 only the lower residues satisfying its bound together with upper. Other fractions have only one sign by this proof. The even-width separate theorem and missing dual audits/base supply remain as stated. No new fixed-width computation, no universal odd gap closure.
