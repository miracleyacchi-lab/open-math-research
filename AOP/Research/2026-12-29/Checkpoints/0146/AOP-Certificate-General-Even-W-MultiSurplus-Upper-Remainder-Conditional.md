# Even-product high-gap upper without an eligible child: multi-surplus mixed base and exact partition rounding

Conditional corollary of the independently audited multi-surplus axial transfer (AOP-Certificate-General-Even-W-MultiSurplus-Rado-Axial-Uniform.md); consume only after that audit. This supplies a direct arithmetic way around the integer-h high-gap remainder when small-factor upper splitting has no eligible independent child. No arbitrary base ranks presumed.

Let W have even dimension M=2q, >=2 small factors, w=sum(d_i-1), delta>=w, g=delta-w+1, C=delta+w-1, h=qg/2. In this note assume h INTEGER, h>=2. For all sufficiently large a the true upper is R=qa+h. Define
 S=min(floor(q/2),floor(h/2)) >=1,
and choose a partition h=s_1+...+s_k into positive integers each <=S, with k=ceil(h/S) (e.g. greedy S and final remainder).
For each required s_i assume the following ACTUAL mixed base independent for every sufficiently large n:
 r_i=qn+s_i full points, beta=0, alpha_0=h-s_i A-fibers, b=n+delta.
The next section supplies this under explicit true-three-factor rank hypotheses, not through an invalid single-factor perfect recursion.

## 1. Direct A-slice upper with exact integer rounding

Choose positive A-block dimensions n_i with sum a, all sufficiently large and
 n_i<=floor[s_i(a+C)/h].
This is possible for all sufficiently large a if k<=C+1. Indeed the sum of the raw bounds equals a+C since sum s_i=h. The sum of their fractional parts is an integer strictly less than k, hence sum of the floors >=a+C-(k-1)>=a. For large a all floors grow, and their total surplus over a lies between 0 and C, so reduce some block sizes by at most C total to achieve exactly a without losing the sufficiently-large-base thresholds.

Put qn_i+s_i full points in each block. Total R. Outside points supply exactly
 alpha_i=q(a-n_i)+h-s_i
A-fibers in block i. The base at n_i and B=n_i+delta uses alpha0=h-s_i and the same r_i. Extend B by a-n_i single dimensions, adding q actual A-fibers at each step. The multi-surplus theorem applies since r_i=qn_i+s_i and s_i<=floor(M/4); it decreases old independent codim by s_i (reaches full when room smaller, then preserves full). Exact final expected codim is
 2q n_i(a+delta) - [(qn_i+s_i)(n_i+a+C) + (q(a-n_i)+h-s_i)n_i]
 = h n_i - s_i(a+C) <=0.
Thus each child fills. Each mixed child full rank occupies a nonempty open of the parent actual point tuple (outside W,B marks can be chosen freely for that child at fixed block assignments), and all meet simultaneously. Actual direct sum of A-slice spans fills at the true upper.

The block-count arithmetic k<=C+1 ALWAYS holds for q even (M divisible by4):
- g=1, h=q/2 integer and >=2, S=floor(h/2), k<=3, while C=2w-1>=3.
- g>=2, S=q/2 (floor(h/2)>=q/2), k=g, while C=g+2w-2>=g.
For q odd and h integer (g even), S=(q-1)/2, k=ceil(qg/(q-1))=g+ceil(g/(q-1)); sufficient condition k<=C+1 is ceil(g/(q-1))<=2w-1. We do NOT claim this exact partition for arbitrary larger g when q odd. In that case an eligible odd-factor singleton split with child actual lower may supply upper instead, as in the earlier addendum.

## 2. Uniform actual mixed base from a true three-factor lower (multi-surplus range)

Decompose W=C^{d0} tensor H (d0 any small factor dimension including odd), P=dim H, w_H=sum_{other}(d_i-1), q=d0 P/2, w=d0-1+w_H. Use the true three-factor lower theorem for (d0,n,n+delta) at all sufficiently large n, in its established scope. Impose
 d0 g>24, d0 w_H>=12.
We prove every actual mixed base r=qn+s, alpha=h-s, beta0, with 1<=s<=S, independent for all sufficiently large n. No finite seed or one-axis matrix perfect assumption is needed.

Split H into its P coordinate words. Distribute r full points and alpha A-fibers as evenly as possible in these slices. Write v0=d0 n/2, s_v=v0+Delta_v for full points. Since r/P=v0+s/P, Delta_v<=s/P+1. Likewise alpha_v<=alpha/P+1=d0 g/4-s/P+1. In slice v its own s_v full three-factor tangents, alpha_v A-directed fibers, and one pure radial line from each full point at each adjacent H word are the EXACT columns. H adjacency changes one factor coordinate and has degree w_H. The actual child tangent dimension is D0=2n+delta+d0-2=2n+C0.

The three-factor true lower ratio is v0+h0 -h0 C0/(2n+C0), h0=d0(g+w_H)/4, and for sufficiently large n its floor is >=v0+h0-1 by quarter-integer arithmetic. Therefore the full child count
 s_v+alpha_v <= v0+d0g/4+2 <= v0+h0-1
using d0 w_H>=12. Select that many actual independent full child tangents and replace alpha_v of them by the corresponding A-directed tangent fibers, proving true mixed child independence on a nonempty open. Every outside adjacent W-label projection is an arbitrary actual pure child radial label, independent from the own point/fiber parameters.

The exact room after all radial lines in slice v is
 (d0g/2-alpha_v)n - Delta_v D0 - sum_{u adjacent v}Delta_u
 >= (d0 g/4-s/P-3)n -(s/P+1)(C0+w_H).
Since s<=floor(h/2)<=d0 P g/8, this is >=(d0g/8-3)n-constant>0 for large n by d0g>24. Thus all actual neighboring radials fit and can be added independently, because pure marks span. Each slice's nonempty opens pull back to actual parent tuples, meet simultaneously. Hence all required mixed base columns independent. The finitely many s between1 and S are covered uniformly by the displayed inequalities (choose n large enough for all).

## 3. Example of a broad non-enumerative scope

For any even product W with all small dimensions >=27 (at least two factors), delta>=w implies delta>=d0+24 for every chosen d0 (other factor alone has degree >=26). The independently audited three-factor long-third true-floor theorem in that scope supplies the required child lower for fixed delta, sufficiently large n. The simple numeric inequalities d0g>24 and d0w_H>=12 then automatic. Consequently whenever q even, the integer-h high-gap upper follows for all sufficiently large a WITHOUT eligible-child or residue assumptions, through this multi-surplus partition. This includes the two-small-factor obstruction W=(a0,b0) with both dimensions 2 mod4 and g odd. The high-gap lower is already available by the general base theorem (also direct via s=1). For q odd the same proof gives the stated finite arithmetic range k<=C+1; other upper cases use separately established smaller-factor true lowers where possible. This is closed only after the multi-surplus theorem and cited true three-factor source are audited. No assertion about low gaps or odd product W here.
