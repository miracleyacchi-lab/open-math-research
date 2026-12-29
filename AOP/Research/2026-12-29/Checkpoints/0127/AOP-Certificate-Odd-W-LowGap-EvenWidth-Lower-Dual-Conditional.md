# Odd W low-gap EVEN-width lower via dual transfers crossing from full to independent

This is a conditional application of the separately audited odd two-deficit paired axial theorem and conditional dual corner theorem. Do not consume either before its actual audit. W has >=3 odd small factors, total M=2q+1,w=sum(d_i-1); target 0<=delta<=w-2 fixed, d=w-1-delta, C=delta+w-1, h=M d/4. For EVEN a sufficiently large, exact true lower is R=M a/2-L where L=ceil h (the ratio is M a/2-h+hC/(2a+C), last fraction <1/4). This theorem is on the lower rank, not the upper or odd final width.

## Mixed full base and repeated corner supply

Fix even n, r=M n/2-1, beta=0, base gap delta0=w-1 (B=n+w-1). Set
 alpha0=M d/2-L+1 (d even),
 alpha0=(M d+1)/2-L (d odd).
These are integers, exactly one smaller than the corresponding low-gap upper alpha base because its deficit is m=L-1. Assume alpha0>2 and an ACTUAL mixed FULL seed with alpha0 A-fibers at some even n0/2>=M-1 with excess e(n0)>=2. At gap delta0 its column excess e(n)=(alpha0-2)n-2(w-1). The simultaneous paired dual corner capacity is 0<=M(w-1)+2-2alpha0<=M(w-1); impose this (it holds in the intended odd W large-factor scopes with d<=w-1). The dual paired corner theorem then gives this full mixed base for every even n>=n0.

A concrete base-supply condition is the true three-factor coordinate mixed full theorem in Odd-W-Dual-Paired-Corner-Upper-Conditional.md §3, now with THIS alpha0 (one smaller than upper value). If W=C^{d0} tensor H, w_H sum of other (dimension-1), d0w_H>=12, alpha0>=w_H+3, and the true lower of (d0,n,n+w-1) is independent for all sufficiently large n, that theorem supplies the full seed. In its coordinate H slices put d0n/2 full points except one word one fewer, three A-fibers there and one at each neighbor; these mixed subsets obtained by weakening actual independent full three-factor tangent blocks, plus genuine neighboring radial lines, all fill on nonempty actual opens. Thus no single-factor matrix perfect assumption. This is a conditional input, not asserted for every odd W/d.

## A-block splitting and the exact dual axial transition

Split a into L even coordinate blocks n_i=2p_i differing by at most2, all sufficiently large (n_i>=n0). Place M n_i/2-1 actual full points in each, total R. Child i must have outside A-fibers
 alpha_i=M(a-n_i)/2-(L-1).
They are exactly the parent's off-block A derivatives, with arbitrary actual outside W,B labels.

Start the full mixed base n_i,b=n_i+w-1,alpha0.
- d even: apply paired B+2 axial transfers (adding M A-fibers each time) for a-n_i-d new B coordinates, even and >=0 for large a.
- d odd: perform first a B+1 extension adding q+1 A-fibers, which preserves full and increases excess by n_i/2-1. Indeed old marks count M n_i/2-1 project surjectively onto (W/U) tensor A with dim q n_i for U span q+1 pure W labels on the new B coordinate, since n_i/2>=1; generic actual marks span, open with old full. Then perform paired B+2 transfers for a-n_i-d-1 remaining coordinates.

The resulting b=a+delta and alpha=alpha_i by exact substitution. The final column EXCESS is
 e_final=(2h-L)n_i-a-C.
The necessary distinction for LOWER proof: we do NOT stop these transfers when excess becomes zero. The exact dual paired axial theorem says:
- full with e>=2 -> full, e decreases2; at e=2 the next state is a perfect independent full state;
- full e=1 -> independent codim1, repairing its sole old relation;
- independent -> independent after enlargement (at zero the new slices are independent, coker2), codim increases2.
Thus if final expected excess <=0, the final child is genuinely independent: the trajectory passes through exact perfect or e=1 repair into independence, and never assumes independence of an overfull state. This is why a FULL seed can supply the lower target.

Write a/2=L p+s, 0<=s<L. The maximum n_i is 2p if s=0, else 2p+2. Since 2h-L>0 in this regime, the largest block gives greatest final excess, i.e. smallest expected room. Equivalently for s>0 its room
 rho_min=-e_final = 4(L-h)p+2s-2(2h-L)+C,
and for s=0 rho_min=4(L-h)p+C.
For nonintegral h, L-h>0, so all sufficiently large even widths have nonnegative room. Thus all mixed children independent after the dual axial transitions. Their independence opens on actual original full-point tuples are individually nonempty (inside full points freely chosen, outside W,B labels freely chosen), hence meet simultaneously. Direct slice sum gives actual true lower independent.

For integral h, L=h and s=0 is fine, or s>0 with 2s>=2h-C. Do not claim the other residues from this split. Since integral h requires d multiple4 (odd M), the parent lower R=M(a/2-d/4) is divisible by every odd small factor d_i. If the same-delta child formed by removing such a factor has a proven true lower at this even width, then the rank t=R/d_i is at or below that child's lower for sufficiently large a (its ratio is higher by a positive constant of at least M_child(d_i-1)/4 at leading constant order, so t is below the stable floor when that constant>=1, as it is for at least two remaining odd factors). Place t points in each singleton small-factor slice. Each own child tangent independent, plus (d_i-1)t opposite radials fit by parent subabundance exact count; generic labels span. Nonempty simultaneous opens imply the parent lower with no remainder. However this child hypothesis must be proved; it is not automatic.

## Scope

This supplies low-gap lower on all sufficiently large EVEN a in nonintegral h ranges under the exact full base condition, with explicit integral residues or a valid child-lower split. It does not use an unproved odd-product stable lower theorem. Combined with the preceding conditional low upper, both ranks are obtained in these precise even-width scopes once the dual repair/corner/base source proofs are audited. Odd final widths and absent true three-factor/base supply remain separate.
