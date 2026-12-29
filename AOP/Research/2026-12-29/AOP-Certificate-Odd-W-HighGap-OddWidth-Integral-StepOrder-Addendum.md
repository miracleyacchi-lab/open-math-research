# Odd high-gap lower: B-axis step-order correction for the integer h residue

This addendum preserves the original AOP-Certificate-Odd-W-Primal-Paired-Corner-Lower-Uniform.md intact. Its hypotheses and exact paired corner / paired axial theorems remain the same. It resolves the avoidable integer-h case for odd final width by changing the order of the SINGLE B extension and the paired B extensions. It does not resolve h fractional part 3/4, nor the odd-width upper, nor absent mixed base supply.

Notation: W odd total dimension M=2q+1 (at least two odd factors), w projective sum, delta>=w fixed, g=delta-w+1, C=delta+w-1,h=Mg/4,m=ceil(h)-1. Assume the required actual independent mixed bases r=M n/2+1, beta=0, alpha=m-1 or m, b=n+delta, for all sufficiently large EVEN n, supplied in the original proof's exact base scopes. In particular the even-width paired corner theorem has capacity 2(r+alpha)<=M(b-w+1) and old codim>=2; these are used BEFORE the following axial operations, to provide the mixed base at the desired even n_i.

For odd final a, put v=a-1 (even), m_o=ceil(h+1/2)-1. For sufficiently large a with residual fraction hC/(2a+C)<1/4 the true critical lower is R=M v/2+q+m_o. Split v into m_o even positive blocks n_i=2p_i differing by at most two, plus one A singleton dimension 1. Assign M n_i/2+1 full points in each even block and q full points in singleton. Total R. Each even block receives alpha_i=M(v-n_i)/2+q+m_o-1 actual A-fibers from outside. The mixed base on n_i uses alpha0=m_o-1, equal either m-1 or m as provided by the base hypotheses.

## Correct axial order

First enlarge B by ONE axis and add q A-fibers. Old mixed interior stays unchanged. The new slice gets r=M n_i/2+1 old W,A marks and U tensor A from q independent pure W marks U. Since W/U dimension q+1 and r <= (q+1)n_i (indeed n_i/2>=1), the r actual pure projected marks can be independent, by spanning, a nonempty open intersecting the old mixed rank-open. New slice columns independent; its codim is
 M n_i-[M n_i/2+1+q n_i]=n_i/2-1>=0.
Thus base codim INCREASES by n_i/2-1. This is an actual one-axis direct-sum extension, not the two-relation paired repair.

Now enlarge B by the remaining even count v-n_i, i.e. k=(v-n_i)/2 paired B+2 steps, adding M actual A-fibers per step by the independently audited two-surplus paired axial theorem. Its hypothesis r+beta=M n_i/2+1 is unchanged and beta=0; it imposes NO new-A corner capacity condition (A fixed). Its codim decreases by two each step. The old paired CORNER capacity used to prove the base was checked before this axial order. Even if one considered the single B+1 before some subsequent corner, its capacity slack would not worsen: left-hand 2(r+alpha) increases by 2q=M-1, right-hand M(b-w+1) by M, slack increases by one. But no later corner steps are used here.

Exact final dimensions: b0=n_i+delta; after one plus v-n_i further B coordinates, b=a+delta. Partial count
 alpha0+q+M(v-n_i)/2 = M(v-n_i)/2+q+m_o-1 = alpha_i.
Initial base codim
 rho0=(M g/2-2-alpha0)n_i-C=(2h-m_o-1)n_i-C.
After the singleton B extension and k paired extensions,
 rho_final=rho0+(n_i/2-1)-2k
          =(2h-m_o+1/2)n_i-a-C.
If this final codim is nonnegative, the preceding paired codims are rho_final+2j, hence each step with a further step to perform has codim >=2 and preserves independence. This is the key order correction: doing the single codim-increasing extension LAST could leave the paired portion prematurely overfull even when this final codim is positive.

## Exact residue scope

Write v/2=m_o p+s with 0<=s<m_o. At the smallest n_i=2p the above room is
 rho_final >= [4h-4m_o+1]p -2s-1-C.
For h fractional parts 0,1/4,1/2, respectively m_o=h, floor(h), floor(h); the bracket is 1,2,3, respectively, all positive. Thus for sufficiently large odd a all children independent with this order. For h fractional part 3/4, m_o=floor(h)+1=h+1/4 and the bracket is ZERO, so this same partition has no nonnegative uniform bound (indeed the smallest-block codim -2s-1-C<0). We do NOT claim that case.

The singleton A block's q actual full W x B tangents are independent for sufficiently large b (b>=q+1 sufficient: distinct B coordinate positions and generic W tangent plus q-1 other radial marks, count w+q<=M). Its outside R-q pure radials can be added independently, since its final expected room is positive of order a/2 (its full/radial count q(a+C)+R, ambient M(a+delta), leading coefficient gap M/2-q=1/2). Its actual nonempty independence open intersects all even-block child opens in the same pure parent point tuple. Thus direct block decomposition proves the true critical lower for all sufficiently large ODD a in residue h mod1 in {0,1/4,1/2}, including the corrected INTEGRAL case.

The original even-width lower remains valid. Remaining hypotheses/cases: absent mixed base supply, odd a with h fractional part3/4, upper in odd a, and even a with integral h upper unless separately solved by an eligible child/other proof. No extension to a purported dual transfer before its independent audit.
