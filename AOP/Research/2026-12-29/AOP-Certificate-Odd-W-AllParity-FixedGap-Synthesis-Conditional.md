# Odd W: both-parity half-surplus/deficit partition synthesis and the exact remaining equal-capacity child reductions

This addendum combines the odd-n half-marker paired transfer theorem (AOP-Certificate-Odd-W-OddWidth-HalfSurplus-Deficit-Transfers.md) with the independently audited even-n two-surplus/two-deficit transfers. Consume the half-marker and paired-corner proofs only after their independent audits. Base-supply hypotheses are explicit. No blanket arbitrary-odd-W fixed-gap theorem, no small-width enumeration, no Lean/H3 run.

Notation M=2q+1 odd product W (all small d_i odd>=3), w=sum(d_i-1). For large axes a,b=a+delta, D=2a+C, C=delta+w-1. In a mixed block at n, a full count r_i=M n/2+e (e may integer/half-integer with correct parity), outside A-fiber count alpha_i=R-r_i where R=M a/2+E is total desired parent rank. The exact mixed block expected room for HIGH gap g=delta-w+1>0,h=M g/4 is
 rho_i=(2h-E)n-e(a+C).
For LOW gap d=w-1-delta>0,h=M d/4, using positive deficit e with r_i=M n/2-e and total deficit E (R=M a/2-E), the room is
 rho_i=(E-2h)n+e(a+C), and excess its negative.
These identities follow by expanding the actual full+outside-fiber column count r_i(n+a+C)+(R-r_i)n.

For all splits, block tangent columns distribute exactly by A coordinate directions. Individually the mixed child labels can be arbitrary actual full marks and outside W,B fiber labels, so the finitely many rank conditions are nonempty opens on their simultaneous actual parent product parameter space. This is the same exact slice decomposition as in the earlier even-product and odd-product proofs.

## 1. Higher gap: all sufficiently large widths LOWER, under both-parity base supply

For sufficiently large a the positive correction hC/(2a+C)<1/4; even and odd parity stable formulas below follow from floor of M a/2+h minus that small positive correction.

Even a: previous paired two-surplus corner/axial lower proof applies with e=1 in m=ceil(h)-1 even-sized blocks and their mixed bases. Require actual independent base r=M n/2+1, alpha=m-1, beta0, gap delta for every sufficiently large even n, obtained from the earlier base supply and paired corner.

Odd a: put k=ceil(h+1/2)-2 and E=k+1/2 (this equals ceil(h+1/2)-3/2). The TRUE lower rank is R=M a/2+E. In particular E<h for ALL four fractional parts of h in multiples of 1/4, and k>=1 for M>=9,g>=1. Split A into k EVEN blocks with surplus e=1 and one ODD block with surplus e=1/2. Total surplus E. Choose sizes within bounded rounding of the proportions
 n_i≈a/E for even blocks; n_odd≈a/(2E).
All grow, and these proportions sum exactly a. They can be rounded to prescribed even/odd parities with bounded errors (choose k rounded even values, remaining a minus sum is odd). Since F=2h-E>E, each room F n_i-e_i(a+C) is eventually positive, for all h fractions including the previously missed h frac3/4.

Each even child needs outside alpha_i=M(a-n_i)/2+E-1. Since a-n_i odd, write t=(a-n_i-1)/2, giving alpha_i=M t+q+k. Start at gap delta with alpha0=k (one of m-1 or m), do SINGLE B+1 adding q A-fibers first (independent, codim increases n_i/2-1; proof from step-order addendum), then t paired B+2 adding M fibers, exactly matching alpha. Final positive room implies every preceding step independent (paired codim decreases two).
The odd child needs alpha_i=M(a-n_o)/2+E-1/2=M(a-n_o)/2+k. Its base at gap delta has r=(M n_o+1)/2, alpha0=k, beta0, genuinely independent by the half-surplus base hypothesis. Apply half-surplus paired axial increments, each codim decreases1, to reach correct outside count. Final positive room implies all steps legitimate. Thus every mixed child independent, parent true lower independent.

### Both-parity mixed base supply

It suffices to have for even n one true independent seed of the required alpha at codim>=2, and for odd n one true independent half-surplus seed of the required alpha at codim>=1, with the positive codim slopes and capacities of respective paired primal corner theorems. The even corner capacity is 2(1+alpha)<=M g, the half-surplus corner capacity 1+2alpha<=M g. Their exact codims at even/odd parity are respectively
 (M g/2-2-alpha)n-C, and (M g/2-1-alpha)n-C/2.
They increase for the high-gap alpha's considered here.

Concrete unconditional dense source: q=(M-1)/2>=w²+3w+3. The odd-perfect-addendum BC singleton-splitting theorem supplies q+1 true independent tangents in W x B for all b>=w+2. For n=1 (half-surplus), r=q+1, b=delta+1=w+g. If g=1 then b=w+1; the same BC singleton bound still supplies q+1 here: ceil((q+1)/b)<=q/w and <=M/(w+1)-(w+1) follows from q bound (as in general even BC arithmetic, now slightly larger ambient M). Thus pure seed codim qg-w. Add alpha arbitrary A-directed radial lines, retaining positive codim since alpha<=ceil(h+.5)-1<=h+.5 and q dense. Extend by odd paired corner for all odd n. For n=2 (even surplus), split into two singleton A lines, put q+1 child tangents each with b=delta+2>=w+2, add q+1 opposite pure radials and alpha common A-fiber radials to each; room in each slice qg-w-1-alpha>0 under dense q. This proves actual n=2 mixed independent seed, then even paired corner all even n. Thus for every odd W satisfying the dense q bound, both critical-base supplies above (including all alpha used here/below) hold for all high gaps without small-width enumeration.

The direct H-coordinate true-three-factor supply also generalizes to each parity if its exact rank scope and inequalities are retained. In each H word r_v differs from d0 n/2 by at most1 (for half-surplus n odd distribute the R=(Mn+1)/2 marks as equally as possible); alpha_v<=d0g/4+2 for the slightly larger upper bases. True child lower >=d0n/2 +d0(g+w_H)/4-1 for all sufficiently large n, so sufficient d0 w_H>=16 permits r_v+alpha_v full independent then replace alpha_v by actual A-fibers. The adjacent radial capacity is positive eventually if d0g>=20 (margin >=(d0g/4-4)n-constant). Thus this is another conditional both-parity base route, respecting the independently established three-factor true lower scope; odd total W alone does not guarantee it.

## 2. Higher gap UPPER and remaining equal-capacity cases

Even a: for nonintegral h, m+1 even blocks surplus1, alpha=m base, negative room eventually (previous proof). For integral h the balanced split alone does not universally fill.

Odd a: let k=ceil(h+1/2)-1, E=k+1/2 (true upper M a/2+E). Use k even surplus-one blocks and one odd half-surplus block. If E>h, i.e. h fractions 0,1/4,3/4, then F=2h-E<E. The same proportions n_i≈a/E, n_o≈a/(2E) give every mixed room F n_i-e_i(a+C) NEGATIVE. Their base alpha is k for both types (possibly m+1 in this upper use), supplied by the hypotheses above including dense BC. Even blocks perform single B+1,q fibers first, then paired M-fibers; odd block paired only. Each independent-base trajectory decreases codim, reaching exact perfect or (even-width two-surplus case) codim1 repair into full; further steps preserve full. All blocks full at final negative room, so parent fills. At h frac1/2, E=h, no strict capacity margin; this partition alone is insufficient.

The two high-gap upper equal-capacity cases are:
- even a, h integral;
- odd a, h half-integer with fractional part1/2.
In either case the exact required R=M a/2+h=M(2a+g)/4 is a MULTIPLE OF M: the numerator (2a+g) divisible by4 in these parity/fraction cases, since M odd. Split any small factor of dimension d0 into d0 singleton lines; assign t=R/d0 identical full counts to all child slices (remaining product M'=M/d0, w'=w-d0+1, g'=g+d0-1). For sufficiently large a the child's true critical lower is at least t, as its stable offset M'g'/4 exceeds M'g/4 by M'(d0-1)/4>=1 provided remaining product >=3 and d0>=3. If that child's true lower result is already actually proved at this width/gap, each slice t full child tangents independent and its other (d0-1)t radial lines fill (parent superabundance exact scaled count). Their nonempty opens meet. Therefore the equal-capacity upper remainder is reduced to the smaller-factor actual lower theorem, not to a same-rank rounding problem. No unsupported child assertion: if the child's base/number-of-factors scope is missing, this remains conditional.

## 3. Lower gap, odd final width with one half-deficit odd block

Let d=w-1-delta>0, h=M d/4, C=delta+w-1. For odd a, true lower deficit E=L_o+1/2 with L_o=ceil(h-1/2), and upper deficit E=L_o-1/2, at sufficiently large a. Choose k=L_o even blocks with deficits e=1 and one odd half-deficit block e=1/2 for lower. For upper choose k=L_o-1 even blocks and one odd half-deficit. Both totals E. Choose proportions n_i≈a/E, n_o≈a/(2E).

Mixed bases at PERFECT gap delta0=w-1:
- even r=M n/2-1 with appropriate alpha0, as in earlier Odd-W-LowGap-OddWidth-Dual-Residues-Conditional.md, now with same total parent deficit E. 
- odd r=(M n-1)/2 with alpha0 specified below.
Each must be an actual FULL mixed base with positive excess, n large enough for its dual marker theorem. The even/odd paired dual corners propagate such base to the respective parity (capacity/excess conditions retained; L<0 full-new-A case usable only if that variant audited).

For even block at odd final a, same formulas as previous singleton odd-width application:
lower alpha0=Md/2-L_o (d even) or (Md+1)/2-L_o (d odd); upper +1. For d even, do single B+1,q+1 A-fibers first (full zero-order new slice, increases excess n/2-1) then paired; for d odd paired only. These match exact outside count M(a-n)/2 - E +1.

For odd block at odd final a, outside alpha_i=M(a-n)/2 - E +1/2. If d even, paired only and alpha0=Md/2-L_o+1 (upper) or Md/2-L_o (lower). Check: for lower E=L_o+.5, outside=M(a-n)/2-L_o, so alpha0=Md/2-L_o; upper+1. If d odd, perform single B+1 with q+1 A-fibers first (new slice projected marks span, increases excess (n-1)/2) then paired; alpha0=(Md-1)/2-L_o for lower, +1 upper. Base excess at half-deficit r=(Mn-1)/2 is (alpha0-1)n-(w-1), positive for large n if alpha0>1. Every paired dual step decreases excess1; after zero preserves independent with increasing codim1.

The local final room/excess is exactly the general formula above regardless parity. Thus for lower if E>h, all room e_i(a+C)-(2h-E)n_i positive with chosen proportions (2h-E<E), so starting full bases traverse into genuine independence as needed. E=L_o+.5>h except h frac1/2 (equal). This closes the earlier odd-width remaining frac1/4 lower and all other strict cases. For upper E=L_o-.5<h in EVERY fractional case. Then 2h-E>E, all excess positive with proportions, so full maintained; in particular previous frac3/4 upper remainder gone. The large odd block's ability to carry half deficit is the new ingredient.

### Base supply for odd n (true three-factor conditional, no single-factor perfect assumption)

At perfect gap delta0=w-1, W=C^{d0} tensor H with odd d0,P=dim H. For n odd, v0=d0 n/2 half-integer. Distribute r=(M n-1)/2 full points among H coordinate slices: floor(v0) in (P+1)/2 slices, ceil(v0) in (P-1)/2. True 3-factor (d0,n,n+delta0) lower hypothesis at sufficiently large odd n, d0 w_H>=12, ensures each low slice's s_v+2 full tangents and each high slice's s_v full tangents independent (rank expected offset d0 w_H/4). Give each low slice two actual A-fibers (weakening extra full tangents). Thus required alpha0>=P+1. Each slice at baseline v0 would have exact count; a high slice's +.5 own tangent and ≤w_H/2 opposing neighbor deficit leaves positive excess n+d0-2; no extra fibers needed. A low slice's -.5 own tangent and ≤w_H/2 neighbor deficit leaves room at most n+d0+w_H-2, filled by its two A-fibers when n large. More rigorously after the independent own full/fiber list, the actual adjacent H-word radial count is at least needed to fill by these total count inequalities. Pure radials span, so each slice's full rank-open nonempty and actual tuple opens meet. Further alpha fibers arbitrary after fill. This proves a full half-deficit odd-base for all sufficiently large odd n under exact hypotheses. For even-base supply use the earlier separate theorem requiring alpha0>=w_H+3; both require actual true three-factor scope. This is not implied simply by the dual transfer alone.

The low-gap lower equal-capacity case at odd a is h frac1/2, and at even a h integral (earlier). In either R=M a/2-h=M(2a-d)/4 is a multiple of M because 2a-d divisible4 in those parity cases. Same singleton-factor split as section2 reduces to child's actually proved lower: t=R/d_small, child's expected lower stable offset differs from t by positive M'(d_small-1)/4>=1 (regardless whether child gap remains low, becomes perfect/high), so t independent if child true lower is proved. All slices counts fit by exact subabundance. This removes purely arithmetic remainder where an eligible child lower is available, but does not supply missing child proof.

## 4. Consolidated scope

With the stated actual both-parity base supplies and audited transfer dependencies, all high-gap lower widths, all high-gap upper widths except the equal-capacity child requirement, all low-gap upper widths, and all low-gap lower widths except the equal-capacity child requirement follow. Equal-capacity arithmetic itself reduces cleanly by divisibility to a lower theorem on a smaller number of small factors. This suggests an eventual all-fixed-gap inductive strategy on number of factors, but the child/base supply for every product (especially small # factors and absent three-factor true floors) is NOT proved here. Perfect gap for odd W already separately established. No universal odd-W AOP, no global AOP claim and no Lean verification.
