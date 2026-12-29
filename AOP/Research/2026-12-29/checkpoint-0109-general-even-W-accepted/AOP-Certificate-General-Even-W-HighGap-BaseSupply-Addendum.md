# Two additional general high-gap base supplies (no single-factor perfect assumption)

Use the independently packaged general even-W foundation and fixed-gap BaseSupply (corrected to require W' >=2 small factors in its earlier mixed-perfect recursion). This addendum provides two independent actual mixed base sources. The second specifically consumes true three-factor ranks without assuming a single-factor matrix perfect seed.

Let small product W have even dimension 2q, w=sum small (d_i-1), gap delta>=w, g=delta-w+1>=1, C=delta+w-1. Desired mixed base is r=qn+1 actual full points, beta=0, alpha=m-1 or m A-fibers, where m=ceil(qg/2)-1. We need independence for every sufficiently large n. This is the exact base used in the subsequent A multi-splitting proof of true critical lower; it also supplies the mixed upper when the relevant child filling arithmetic permits.

## A. General n=1 base from invariant secant bound

The primary source Blomenhofer–Casarotti, Invariant secant varieties (arXiv:2312.12335, PDF https://ir.cwi.nl/pub/34766/34766.pdf#page=6), Corollary 3.5 and its Segre-Veronese specialization Theorem 4.8, proves in our notation that generic pure W tangent spaces are independent at rank s whenever s<=2q/(w+1)-(w+1). Indeed the affine Segre cone is an invariant irreducible variety of dimension w+1 in the irreducible tensor product representation of the product of the GL groups, and the result is in affine dimension convention.

Assume
 q >= (w+1)(w+2)+1 = w²+3w+3.
At n=1 the format is W x C^(w+g). Let b=w+g. Distribute q+1 full points among b coordinate B slices as evenly as possible, with each slice count s_i<=s=ceil((q+1)/b). Since b>=w+1,
 s <= (q+1)/(w+1)+1 <= (q-1)/w
and
 s <= (q+1)/(w+1)+1 <= 2q/(w+1)-(w+1).
(The first inequality with the q bound follows on multiplying by w(w+1); the second is exactly the stated q threshold.) At a slice, the actual columns consist of s_i full W tangents and q+1-s_i radial W lines from other slices. By the cited bound its own W tangents are independent. Adding pure radials preserves independence because the total columns q+1+w s_i<=2q, and pure W points span. Each slice's independence is a nonempty open in the entire actual tuple; all meet. Thus q+1 actual full tangents are independent. This proof is by genuine singleton slice columns and cited true rank theorem, not an arbitrary subspace approximation.

The residual dimension at n=1 is qg-(2w+g). Since alpha<=qg/2, the remaining mixed codim is >=(q/2-1)g-2w>0 under the q bound. At n=1, each A-fiber is a pure radial line in W tensor B, so choose alpha more actual pure radial vectors independently. This supplies BOTH mixed base signs at n=1. The general primal corner transfer applies with r+alpha<=qn+qg and positive codim, whose coefficient qg-2-alpha>0, yielding the desired independent base at all n. It follows that every such W has the high-gap critical lower for all sufficiently large widths using A multi-splitting, as well as critical upper whenever the pure/mixed upper split condition of FixedGap-BaseSupply is satisfied. If a removable factor has child W' even and satisfies the same q' bound, with q'g even when needed, binary/ternary/d-way singleton split gives the upper without rounding restriction. No child-single-factor perfect or nondefectivity assumption is used. The q bound also implies q>=4w, so the earlier general low-gap n=1 dual base has positive excess; combined with general stable lower it covers ALL low gaps eventual for such W.

## B. Direct coordinate H-slice supply from a true three-factor floor

This theorem applies even if the selected small factor has odd dimension. Decompose W=C^{d0} tensor H where H consists of all other small factors, dim H=P>=2, w_H=sum_{other}(d_i-1), w=d0-1+w_H. Parent dim W=d0 P is even by hypothesis. Let the selected three-factor format (d0,n,n+delta) have true critical lower independent for every sufficiently large n (use only an actually established mathematical theorem with that scope). Impose simple sufficient inequalities
 d0 g >=16, and d0 w_H>=12.
Then BOTH desired parent mixed bases are independent for every sufficiently large n.

Proof: use the coordinate basis of H. Allocate the r=qn+1 full points as evenly as possible among its P coordinate words, with slice counts r_v=floor(r/P) or ceil(r/P). Write v0=d0 n/2, r_v=v0+Delta_v. Because r/P=v0+1/P and v0 integer or half-integer (if half-integer P is even by parent even product), one has Delta_v<=1 and |Delta_v|<=1. Allocate alpha A-fibers as evenly as possible to these same H coordinate words, so alpha_v<=ceil(alpha/P)<=d0 g/4+1. Each A-fiber carries just that H coordinate word, an arbitrary first-small-factor pure label, and arbitrary B label.

The actual tangent columns decompose by H coordinate word: at word v, the full points in its own slice contribute full three-factor tangents on C^{d0} tensor A tensor B. A full point at a word u differing from v in exactly one H factor contributes one radial three-factor line to slice v (its derivative in that factor toward the desired coordinate). Words differing in two or more factors contribute nothing to that slice. The H Hamming graph has exactly w_H neighbors at each word. Existing A-fibers stay in their own word, so slice v has r_v full three-factor tangents, alpha_v A-fibers, and sum_{u adjacent v} r_u pure radial lines. This uses true tangent coordinate columns, not a coarsening into all opposite slices.

Let D0=2n+C0 with C0=delta+d0-2. The expected three-factor critical value has exact ratio
 d0 n(n+delta)/D0 = v0+h0 - h0 C0/(2n+C0),
 h0=d0(g+w_H)/4.
For sufficiently large n the last fraction is positive and <1/4. Since v0+h0 is a multiple of 1/4, its floor then is ceil(v0+h0)-1, at least v0+h0-1. Thus
 r_v+alpha_v <= v0+1+d0g/4+1 <= v0+h0-1
by d0 w_H>=12. The true three-factor lower hypothesis therefore gives independence at r_v+alpha_v full points. Replace alpha_v of these full tangent blocks by their actual A-directed tangent fibers (subspaces of those same full tangents), proving the independent mixed child rank for a nonempty open in its actual full and A-fiber labels. Its A-fiber labels require only the d0,B vectors, so can be viewed freely; their extra A point labels used for the witness can be forgotten.

After adding all neighboring pure radial marks the remaining room in slice v is
 d0 n(n+delta) - [r_v D0 + alpha_v n + sum_{u adjacent v}r_u]
 = (d0g/2-alpha_v)n - Delta_v D0 - sum_{u adjacent v}Delta_u.
It is at least (d0g/4-3)n-(C0+w_H), which is >=0 for sufficiently large n since d0g>=16. Thus after choosing its independent mixed child span, all neighboring radials can be added independently for generic actual pure labels, by spanning. For any given slice, the neighboring full label tuples are freely available actual three-factor points, distinct from its own tangent and A-fiber parameters. This proves a nonempty independence open in the entire parent full and assigned fiber point tuple. All coordinate-slice opens meet simultaneously by irreducibility. The direct sum gives exactly the original parent mixed independence. No single-factor perfect/mixed theorem is assumed.

This is a uniform supply from a TRUE three-factor floor at the selected dimension d0, including odd d0. For example where the independently audited established three-factor theorem covers d0>=7, fixed delta>=d0+24 and all sufficiently large n in its long-third scope, this theorem applies under the two inequalities. If d0>=16 and w_H>=1, both numeric inequalities are automatic except potentially the source delta condition, so it reaches arbitrary large minimum dimensions and arbitrary numbers of further factors. For smaller d0 or smaller g one must explicitly check the inequalities; no claim is made outside them. The three-floor lane's new long-third theorem must pass its independent mathematical audit before it is consumed.

## C. Consequence and correct scope

Supply A or B gives both mixed lower/upper bases directly (no single-factor perfect recursion). A multi-splitting gives pure true lower for all sufficiently large a; upper is controlled by the exact h_B arithmetic or singleton-factor split with a true child lower, as in FixedGap-BaseSupply. Supply A gives the lower for any qualifying even W, and preserves applicability under further factors by the earlier at-least-two-factor mixed recursion. Supply B gives a new route from odd or even d0 three-factor ranks, but the CHILD product after any binary/other factor upper split must itself meet a proved lower scope; do not assert this automatically. Even-product perfect seeds and low-gap theorem remain independent of these high-gap hypotheses. Odd total product W remains a separate open obligation.
