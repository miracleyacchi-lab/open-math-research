# First-order physical kernel transfer without source privacy, and arbitrary perfect high/low density

PAPER theorem. Removes private-source hypothesis of prior CrossWordActualTransfer in a broad first-order setting. Generalizes a single physical moving axis to any designated active set of physical axes, with an actual off-active mover slot for each flow. The derivative is block-diagonal by inactive-coordinate planes, and all block minors are simultaneously nonzero on one generic set of actual movement amplitudes; other-plane spill is not artificially discarded. Also gives unconditional explicit perfect families with ANY rational core fractional gap t/d, dense highs up to t=d−1, using only elementary three-core independence. This is not an unrestricted AOP claim or a higher-order privacy removal. No Lean/H3 change.

## 1. Actual central tangent packet and local rank probes

Let Y itself be any actual Segre product with ambient vector dimension N0 and affine tangent dimension D0. Append any actual factor list q_i≥2, i=1,...,s, s≥2. Coordinate words w=(w_i) index the direct-sum word spaces (each is a copy of the actual core ambient). Put r_w actual core owners at each word, with true independent ordinary core tangents at each needed count r_w (including zero if permitted). Each actual full affine tangent has its D0 genuine core tangent columns at its own word and exactly one literal incoming core radial column at each word obtained by changing one appended coordinate to a different basis label. These are true partial derivative/replacement columns of the physical Segre tangent, not auxiliary freely supplied subspaces. Thus the central linear map A(0) is a direct sum of actual word maps; I_w=Σ_neighbor r_v literal incoming radials at w and
    G_w=N0−D0 r_w−I_w.
The earlier fully proved GenericCoreDonorLower elementary local core-probe theorem shows that, at a simultaneous nonempty actual generic-core open, word rank is min(N0,D0 r_w+I_w). A central high G_w<0 has actual kernel K_w of dimension k_w=−G_w, a low G_w>0 has actual cokernel Q_w dim G_w. The global kernel and cokernel split as these direct sums, since each literal central column belongs exactly to one word summand.

For each high choose distinct literal incoming radial columns from different actual neighboring owners, at most k_w. The coefficient functionals on its exact kernel are independent: deleting these columns leaves full word span on a nonempty actual open because remaining own independent tangents plus generic true radials have at least ambient column count; then any specified coefficients can be canceled against remaining spanning columns. For each low choose distinct actual core owners whose words are distant (Hamming≥2) from this low, at most G_w. Their pure core radials projected into its exact cokernel are independent at a nonempty actual open because they are independent actual variables from its local neighborhood and pure core tensors span the whole ambient. There are no forced duplicate classes in this first-order proof. All these finitely many rank-open requirements on the same product of genuine core label spaces are simultaneously satisfied by irreducibility. We choose ONE such actual tuple. This supplies the exact coefficient and cokernel probe facts needed below; no prior ordinary rank at the desired full format is assumed.

## 2. Exact active-plane arbitrary flow hypothesis

Choose ANY nonempty subset J of actual appended physical axes, called active; require at least one inactive appended axis. A plane consists of words with all inactive-coordinate labels fixed, and varying only active coordinates. Suppose we have integral nonnegative flows from highs w to lows v, each differing in exactly ONE active physical axis j∈J (j may vary by transfer). For each individual flow unit choose a DISTINCT actual moving owner label (u,owner index), where u is a word differing from its source w in exactly ONE INACTIVE coordinate l∉J. The owner populations must genuinely supply all these distinct slots globally. This is the only spatial slot requirement; no source privacy, no minimum distance among highs or lows, and no prohibition on movers themselves being high/low owners. Require at each high total outgoing flow t_w≤k_w, and at each low total incoming t_v≤G_v. The chosen incoming columns at a source are the literal l-axis replacement arms of its assigned mover owners to that source; they are distinct actual neighboring owner columns. Its target v is distance2 from u (different active j and inactive l), so its assigned pure radial probes are distant and globally distinct as required in §1.

Then the actual full Segre tangent span for these owner counts has rank at least
    rank A(0)+Σ_flow units.
In particular if every high kernel is saturated, the whole tuple is independent; if every low cokernel is saturated, the whole ambient is spanned. This is an actual first-order rank theorem valid for arbitrary mixed sign word configurations satisfying the stated integral flow, owner-slot and true core premises. It does not require sparse high codes or target separation, and it does not assume every arbitrary word allocation has such a flow.

## 3. True derivative structure on the physical product

For each chosen mover label, its designated source w and target v differ in j∈J; the movER word u differs from w in l∉J. Move only its actual appended j-factor vector from coordinate e_(w_j) to e_(w_j)+t λ_u e_(v_j) with a common deformation variable t and independent amplitude λ_u for EACH distinct moving owner. All other physical owner factors (including its actual core tuple) are unchanged. Every unselected owner is fixed. Use actual tangent columns given by the core tangent basis times all appended vectors, plus each extra-axis replacement by every other original basis label. These remain true affine tangent spanning columns for all t near zero, because the unchanged original replacement coordinate vectors complement the moving e_a+tλe_b line (its e_a coefficient stays1). In particular the j-axis replacement columns of this mover are constant in t: replacing the moving factor by the fixed basis vector removes all dependence on its original movement.

The exact derivative at t=0 of a moved owner's core tangent column occurs at the word with only j changed to v_j. For any extra-arm column on a different axis h≠j, its derivative likewise occurs at the word of its original central arm with only j changed. An extra-arm on j derivative is zero as just noted. Unmoved owners' columns derivative vanish. Thus every derivative contribution from every central word stays inside the SAME inactive-coordinate plane as that central word, EVEN if it arises from a mover designated to a different plane. Projecting derivative contributions from the true kernel of A(0) to its true cokernel preserves this direct sum by planes. Denote the projected first-order map
    B(λ)=π_coker(A(0)) A'(0;λ)|ker(A(0)) = ⊕_plane B_plane(λ).
Entries are scalar linear polynomials in the common independent actual λ parameters, after fixing the single actual central tuple and kernel/cokernel bases.

For a chosen mover assigned to plane f, its word u is outside f (differs in the one inactive coordinate l from w). Among all its central columns, exactly ONE lies inside plane f: its literal l-arm replacing that coordinate by the precise source label. Its core columns occur in another plane; any arm on a different inactive coordinate cannot restore l; other l replacements miss the exact f coordinate; any active arm does not change inactive coordinates. Therefore inside its OWN designated plane its entire projected derivative contribution is exactly the rank-one map
    λ_u · (assigned source kernel coefficient functional) · (assigned target pure core radial in Q_v).
There is no other entry of that mover in its designated plane at all. A mover can contribute elsewhere (including derivatives of its own core block in its actual physical word), so simply asserting its global privacy would be false. The following actual rank-open argument handles all those other-plane contributions.

## 4. Simultaneous block rank despite real other-plane spill

Fix a particular plane f. To show a rank minor of its own B_f(λ) is a NONZERO polynomial, specialize all amplitudes of movers designated to OTHER planes to zero, and all its own designated mover amplitudes to1. This is a valid specialization of the full actual polynomial motion family, not deletion of the source columns or a modification of the central tuple. Under this specialization the preceding rank-one description is exact for every mover contributing to f. The selected source coefficient map is onto the coordinate vector space of all designated outgoing unit coefficients (by §1 separately at each source high), and the assigned target pure radials are independent in the target cokernels (by §1 separately at each target low). Hence the specialized B_f has rank exactly the number of flow units in that plane. In particular at least one square minor of that order is nonzero at this specialization. For every plane choose one such minor. Each is a nonzero polynomial on the SAME common complex amplitude space. Their product is nonzero (polynomial ring integral domain), so simultaneous nonvanishing is possible. Choose a single common amplitude vector with ALL chosen minors nonzero. This is why other-plane spill, which is real and not in general zero, does not obstruct the joint rank witness. Since B is block-diagonal by inactive planes for EVERY amplitude, its rank is at least Σ_plane assigned flows at that common amplitude.

Finally the standard first-order physical rank lower bound is exact here. Choose constant domain/image bases for the linear family A(t) so that at t=0 a rank-r central pivot block is invertible, and the other three blocks are zero after eliminating central row/column dependencies. At small t the same pivot block P(t) is invertible. The Schur complement S(t) of P(t) has S(0)=0 and first derivative the projected kernel→cokernel map B(λ), since both off-diagonal blocks vanish at zero and their product is order≥2. A nonzero t_f-by-t_f minor of B implies the corresponding Schur minor has first leading term t^t_f times that nonzero determinant. Thus rank S(t)≥rank B for some sufficiently small nonzero t on the complex field (or over its rational deformation field), and rank A(t)≥r+Σ_flow. Every column is an actual physical full tangent column along the true Segre owner curves. This proves §2's rank theorem; no matrix formalism replaces an actual geometric witness.

In particular with J={one physical axis} this is the arbitrary same-axis fibers theorem. Choosing many active axes permits actual simultaneous one-step transfers across those axes and arbitrary dense high-low patterns within the larger planes, still provided genuine off-active movers fit the populations.

## 5. Separate first-order target-privacy criterion, allowing all axes active across flows

One can also remove source privacy WITHOUT a common active set if each flow unit has the following local target privacy. It is a first-order motion along a single changed physical axis j with mover u off that direction, adjacent to its source as above. Suppose the terminal mover word u' obtained by making that j change is NOT low, and its sole neighboring low word is the assigned target v. (This holds automatically if the global low words have distance≥3 and u' is adjacent to v.) No requirement on how many high words are adjacent to u, and different units can use entirely different physical axes j.

Then every projected derivative of every column of this mover into ANY low cokernel is zero except its designated arm into v. Indeed its own core derivative at u' vanishes upon projection to low cokernels; its j replacement derivative is zero; any other arm derivative lands at a neighbor of u' and can hit only v. The unique arm hitting v replaces the mover's off-axis coordinate l by v_l=w_l, so its original column is exactly the designated source incoming arm. This is a literal target-privacy statement, not a hypothetical cancellation. Consequently the entire first-order projected map is exactly the chosen rank-one flow sum as in §4 specialization, now globally, with source coefficient probes onto and target radials independent from §1. Thus all previous rank conclusions follow from the same Schur derivative argument with no common active set. This is particularly useful for dense highs surrounding sparse separated LOW sinks; it requires actual target-private mover positions and one-step source→target flow (not higher-order routes).

## 6. Direct arbitrary fractional core density t/d theorem, including very dense highs

Distinguish ONE actual appended physical factor of size d≥2 as active j. All other appended dimensions any ≥2, with at least one other factor. Let Pperp be their product and Hperp their Σ(size−1), D=D0+Hperp+d−1. Fix arbitrary integer t with 1≤t≤d−1, and a base own count r0≥1 such that true ordinary core tangents at r0,r0+1 are independent. Suppose
    g=N0−r0D, d g=tD,
    r0+1≥D−d−(g−t).
The equality is arbitrary core fractional density g/D=t/d, not the former sparse-code density 1/τ. Use SAME owner allocation in every inactive word fiber: t of the d active labels have r0+1 owners, remaining d−t labels have r0. Since Hperp neighbors preserve active label and the d−1 active neighbors have total d r0+t−r_w, the exact word gap equals
    G_w=N0−(D0+Hperp−1)r_w−(d r0+t).
At low-count labels this gives g−t=t(D/d−1)>0; high-count labels have gap g−t−(D−d)=−(d−t)(D/d−1)<0. Here D>d from D0≥1 and Hperp≥1, and these numbers are integers as actual ranks (even if D/d not itself integral). Each actual fiber is exactly balanced: total high kernel t(d−t)(D/d−1) equals total low conormal (d−t)t(D/d−1). Since every high label and each low differs only in j, the whole bipartite transportation problem within each fiber is complete and admits an integral full matching by elementary greedy allocation of unit counts. No approximation of widths or signs.

Fix one OTHER actual physical axis l of size≥2, a cyclic fixed-point-free shift by +1 on its labels. For every high source word w choose all its designated mover owners from the word u obtained by this single l shift. This word is at same active high label and has actual population r0+1. The source→mover word map is a bijection on all high words because the shift is a permutation preserving the active label. Thus each mover word is allocated at most one high's needed outgoing unit count k_w=(d−t)(D/d−1), which fits by the displayed r0+1 capacity condition. Distinct actual owner indices within each mover word supply distinct labels, also globally. Each target is at distance2 from these assigned pure labels, so the actual coefficient/probe hypotheses are fulfilled. The source privacy assumption would generally fail (u itself is a high and can neighbor numerous other high words), but the first-order single-axis block theorem precisely handles it. Thus full matching proves both independent and spanning at the exact integer
    r*=Pperp(d r0+t)=Pperp d N0/D.
This yields every ordinary rank by actual deleting/adding. The density can be arbitrarily HIGH t=d−1 or any intermediate t, not just isolated sparse highs.

## 7. Unconditional skew elementary core realizing EVERY such density

For ANY d≥2, integer 1≤t≤d−1 and ANY other actual appended list (nonempty, dims≥2), let H=Hperp+d−1 and choose any integer zeta≥2. Define actual core sizes and base counts
    a=d zeta+1,
    b=d² zeta²+d zeta(H−1)−t zeta,
    L=a+b−2, E=L+H, r0=ab−E,
    z=t zeta, c=r0+z.
All positive; b>0 directly since d(H−1)≥d>t. Because b=d zeta(a+H−2)−t zeta, exact multiplication gives
    ab=zeta(dE−t),
    r0=(d zeta−1)E−t zeta>0,
    D=D0+H=ab+z=d zeta E,
    g=N0−r0D=E z=t zeta E.
Here N0=abc, D0=L+c. Thus exact g/D=t/d. All true own count inputs through r0+2 have elementary independent actual core tangents: p≤c because z≥2, and p≤ab−L because E=L+H with H≥2. The previously proved elementary three-core C-coordinate argument applies in that entire range: in every C slice p pure AB C-arm radials, and in each occupied slice the own AB tangent adds L independent projected directions since its other p−1 generic pure AB radials are independent modulo its dimension L+1; common open gives rank p(L+c). This is self-contained and invokes neither CP0284 nor H3/AOP classification.

The high kernel equals (d−t)(zeta E−1); its available mover count r0+1 exceeds it because
    r0+1−(d−t)(zeta E−1)=(t zeta−1)E−t zeta+d−t+1≥0
using t zeta≥2 and E≥a≥t zeta. Therefore the direct density theorem §6 applies with actual all-rank result, for every d,t of full range and every other appended factor list. This constructs explicit infinite perfect families across ANY prescribed rational fractional density in (0,1), arbitrary actual extra order/mixed dimensions (at least the active and one other axis), with t=d−1 genuinely dense highs. It is NOT a statement about arbitrary already fixed complete formats, nonperfect ordinary ranks or low-aspect true core. The genuine first-order arbitrary active-plane transfer is more general conditionally; nonperfect or multi-plane residual transfer outside its flow gate remains open.

## 8. Replay scope

The replay checks the new exact combinatorial first-order block destinations for multi-active planes, fixed shift slot supply, direct density count/gaps/whole critical for all t of many d, and the explicit elementary core integer gates. It does not compute or recheck tensors, nor infer actual independence from finite samples. The geometry and inequalities are proved above.

```python
#!/usr/bin/env python3
"""New physical first-order block destinations and direct perfect density arithmetic."""
from itertools import product
from fractions import Fraction
from math import prod
def change(w,j,a):
    t=list(w);t[j]=a;return tuple(t)
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
qs=[2,3,2,4,2];s=len(qs);active={0,2,3};inactive=set(range(s))-active
W=list(product(*[range(q) for q in qs]))
def plane(w):return tuple(w[i] for i in sorted(inactive))
checks=0
for u in W:
    for j in active:
        for a in range(qs[j]):
            if a==u[j]:continue
            up=change(u,j,a)
            assert plane(u)==plane(up)
            for h in range(s):
                for b in range(qs[h]):
                    if b==u[h] or h==j:continue
                    before=change(u,h,b);after=change(before,j,a)
                    assert plane(before)==plane(after)
                    checks+=1
    for l in inactive:
        for b in range(qs[l]):
            if b==u[l]:continue
            w=change(u,l,b);f=plane(w)
            columns=[(None,u)]+[(h,change(u,h,c)) for h in range(s) for c in range(qs[h]) if c!=u[h]]
            matching=[(h,q) for h,q in columns if plane(q)==f]
            assert matching==[(l,w)]
            for j in active:
                for a in range(qs[j]):
                    if a==w[j]:continue
                    v=change(w,j,a);assert hd(u,v)==2
print(f"PASS: {checks} active-plane physical derivative destinations; unique designated off-plane arm")
# Simple target-private check.
W=list(product(range(2),repeat=3));lows={(0,0,0),(1,1,1)}
for u in W:
    for j in range(3):
        up=change(u,j,1-u[j]);targets=[v for v in lows if hd(up,v)==1]
        if up in lows or len(targets)!=1:continue
        v=targets[0]
        if v[j]!=up[j]:continue # only off-j designated incoming arm
        hit=[]
        for h in range(3):
            if h==j:continue
            w=change(u,h,1-u[h]);out=change(w,j,up[j])
            if out in lows:hit.append((w,out))
        assert len(hit)==1 and hit[0][1]==v
print("PASS: target-private physical single-step derivative check")
cases=0
for d in range(2,35):
    for t in range(1,d):
        for passive in [(2,),(3,4),(2,5,7)]:
            Hperp=sum(q-1 for q in passive);H=Hperp+d-1;Pperp=prod(passive)
            # The fixed off-axis shift is a permutation, preserving active high label.
            sources=list(product(range(t),*[range(q) for q in passive]))
            movers=[change(w,1,(w[1]+1)%passive[0]) for w in sources]
            assert len(sources)==len(set(movers)) and set(sources)==set(movers)
            for zeta in [2,3,10]:
                a=d*zeta+1;b=d*d*zeta*zeta+d*zeta*(H-1)-t*zeta
                L=a+b-2;E=L+H;r0=a*b-E;z=t*zeta;c=r0+z
                D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
                assert r0>0 and r0+2<=min(c,a*b-L)
                assert D==d*zeta*E and g==t*zeta*E and d*g==t*D
                glo=g-t;khi=D-d-g+t
                assert glo==t*(zeta*E-1) and khi==(d-t)*(zeta*E-1)
                assert t*khi==(d-t)*glo and r0+1>=khi
                assert Fraction(Pperp*d*N0,D)==Pperp*(d*r0+t)
                cases+=1
print(f"PASS: {cases} exact direct perfect profiles, every 1<=t<d<=34, mixed passive lists and shift slot gates")
```

```
363392ceb5771263ad107fd3de283ea16228f24be0bf72b42fc0f402f920c3a1  -
PASS: 2784 active-plane physical derivative destinations; unique designated off-plane arm
PASS: target-private physical single-step derivative check
PASS: 5049 exact direct perfect profiles, every 1<=t<d<=34, mixed passive lists and shift slot gates
```
