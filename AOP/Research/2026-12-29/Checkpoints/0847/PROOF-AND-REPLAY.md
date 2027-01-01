# Privacy-free active-plane higher-order physical transfer

PAPER addendum to PrivacyFreeActivePlane and HigherWordDonorTransfer. The actual full polynomial tangent map (not only its first derivative) is block-diagonal by inactive-coordinate planes when every owner motion is confined to active physical factors. This permits true higher-order transfer between arbitrary high and low words of each plane without global source privacy. The theorem is conditional on genuine owner slots, class separation, core independence and integral flows; it is not unrestricted AOP/Lean closure.

## 1. Exact hypotheses, actual word capacities, and donor classes

Use the same actual Segre core Y with ambient N0, affine tangent D0 and true ordinary independent core tangents at every own count r_w. Append s true physical factors q_i≥2. Choose nonempty active index set J; plane f fixes coordinates outside J. Actual central gaps are G_w=N0−D0r_w−Σ_neighbor r_v, exact word rank min(N0,D0r_w+Σ_neighbor r_v) by the established generic-core probe theorem, with high kernel dim −G_w or low conormal dim G_w. Let an integral flow be specified from highs w to lows v IN THE SAME plane, differing in any nonempty active-coordinate set L⊆J. Require each source sends at most its true high kernel dimension and each target receives at most its true low conormal dimension.

For each individual flow unit supply distinct genuine owner slots:
* mover at word u obtained from w by changing one INACTIVE coordinate l (nonzero difference); its designated central incoming arm at w replaces that coordinate l;
* for every nonempty proper S⊊L an immobile donor at the word w_S obtained by making exactly the target-coordinate changes indexed by S on w, then changing an INACTIVE spare coordinate other than l to a different label. That donor's spare replacement column goes literally to intermediate word w_S.
Impose exactly the same true duplicate-class condition as HigherWordDonorTransfer: mover and all its assigned donors are one COMMON actual core label, distinct role slots; within every class all member words have pairwise Hamming distance≥3 and all are distant (≥2) from the assigned low target. Classes are disjoint among flow units, as actual owner slots. No donor is made moving in another role. NO global source privacy is imposed. Distinct owner labels for different classes remain independent variables.

These class hypotheses can be realized by the earlier colored spare construction wholly on inactive axes: pick one inactive mover axis l, then one unused inactive spare for each of the 2^ceil(log2(|J|+1)) colors (possibly fewer if some unused). Assign distinct nonzero vectors in (Z/2)^ceil(log2(|J|+1)) to active positions, color each S by their sum. Use color-specific spare at fixed nonzero offset. Mover versus donor differs in |S| active positions plus two distinct inactive axes. Donors of different colors differ in at least one active position and two spare axes; donors of equal color differ in ≥3 active positions. Every member is distant from target, since proper S omits a changed active coordinate and has spare offset, while mover has all active differences and its off-active offset. The color mechanism uses characteristic-two LABELS only; every real core tangent and motion is over C. Enough actual owner slots must still be supplied, e.g. via coarse per-word counts; THE THEOREM DOES NOT ASSUME THEY ALWAYS FIT.

By the GenericCoreDonorLower argument, the common actual irreducible product of distinct class-label parameter spaces has simultaneous generic opens for true central word ranks, high coefficient-pivot surjectivity on designated incoming mover columns (at most −G_w), and independent distant pure radial probes assigned to a low (at most G_v). Indeed class Hamming separation≥3 ensures no two members in a local closed neighborhood; probe classes are distinct and absent from their target neighborhood. Consequently all relevant local variables and selected probes still project onto the required independent pure-core variable product, even across other planes. Fix ONE such actual tuple.

## 2. The entire true tangent family preserves inactive word tags

For every moving owner choose one amplitude λ_u (distinct actual mover labels have independent amplitudes). If its assigned target differs from source along L, move its actual factors in those positions via
    e_(w_i)+t λ_u e_(v_i), i∈L,
leaving all other actual factors/core tuple unchanged. Inactive-coordinate labels (all positions outside J) NEVER move for any owner. Use the same true affine tangent column basis as PrivacyFreeActivePlane: actual core tangent columns times appended vectors, and literal extra-factor replacement columns with fixed coordinate basis replacement at that axis (original coordinate excluded). These are genuine spanning columns near t=0; core tuple fixed, active moving lines retain their original coordinate coefficient1.

Each column's central t=0 inactive word tag remains exactly the SAME throughout this actual polynomial deformation: core tangent columns preserve the owner's inactive tuple, active extra replacement never changes it, and inactive replacement changes precisely that one inactive coordinate to its fixed replacement label. Thus the entire polynomial column map decomposes
    A(t,λ)=⊕_planes A_f(t,λ)
by inactive word tag, not merely its derivative. For an owner u placed as mover for some plane f, its inactive word differs from f at precisely l. Among ALL its actual central columns, exactly one belongs to f and therefore exactly one of its polynomial columns stays in f: the literal incoming radial arm replacing l by the precise source f label. (Own core columns and active replacements retain the off-plane tag, any other inactive replacement cannot restore l, and other l replacement labels still miss f.) This is the same exact tag argument of PrivacyFreeActivePlane; it is true for any order of simultaneous ACTIVE motions. A mover may have many other moving columns in OTHER planes. They are real physical spill columns; no fictitious global privacy is claimed.

## 3. Actual higher-order proof in each plane, then simultaneous specialization

Fix one plane f. For its block minor proof alone specialize λ_u=1 for movers designated to f, and λ_u=0 for all movers designated to other planes. This keeps their actual owner/core labels and columns in place; it ONLY sets the movement to zero in the same genuine polynomial family. Donors are all immobile as required. Inside f, each still-moving owner has exactly the ONE designated incoming radial arm in that plane, as just proved. Therefore at a source high w of f, the local true central kernel coefficient surjectivity from §1 allows choose a central relation vector for each selected outgoing unit with coefficient1 on that unit's moving arm and0 on all OTHER selected moving arms in that source word. Other moving arms in f belong to other source words and cannot occur in a central relation supported in w. Any other columns occurring in that relation are stationary under this specialization. Thus the global source privacy hypothesis of HigherWordDonorTransfer is REPLACED by actual inactive-plane tag uniqueness in this specialized block.

The constant central relation cancels its t=0 term exactly. Its sole moving selected arm has expansion over real coordinate words w_S (S⊆L) with coefficients t^|S| times the chosen literal common pure core vector. For each nonempty proper S, subtract the corresponding t^|S| multiple of the actual immobile donor's spare replacement column. These columns lie in plane f as specified, exactly at w_S with that same core label, so cancellation is vector equality in the genuine actual image. The remaining combination is t^|L| times the pure core radial at the actual target v; division by t^|L| for t≠0 produces that exact projected probe. This applies simultaneously to every selected outgoing unit in plane f, with no uncontrolled higher-order terms from other-plane movers because only for this minor they were specialized immobile.

Choose central rank pivot columns for A_f(0). Their actual deformed columns tend to those pivots as t→0. The divided target radial combinations for all designated units are independent modulo central target spans by §1. Thus the central pivot columns together with all divided combinations are independent for some small nonzero t; they belong to the actual column span of A_f(t,λ). Therefore at least one square minor of order (central plane rank + assigned flow units of f) of the ACTUAL block A_f(t,λ) is nonzero at this legitimate specialization. This chosen minor is a nonzero polynomial in the COMMON λ amplitude variables and t. Repeat independently for every plane (using potentially different specializations solely to prove each polynomial nonzero). Their product in the polynomial ring is nonzero, so there is one complex (t,λ) with all chosen minors simultaneously nonzero (can multiply by t to ensure t≠0). Block diagonal ALL-order structure from §2 then gives the true full rank lower bound
    rank A(t,λ) ≥ rank A(0)+Σ actual flow units.
No simultaneous setting of incompatible zero amplitudes is performed: each setting only CERTIFIES a nonzero polynomial, and a single generic parameter tuple satisfies ALL minors together. Other-plane spill therefore does not invalidate the final common physical geometry.

If every high relation dimension is assigned, this rank lower bound equals total true column count, giving independent tangent blocks. If every low conormal is assigned, it equals ambient, giving spanning. At actual adjacent critical ordinary ranks these certificates imply all ranks by deletion/addition. This proof uses exact real Segre columns and not merely abstract graph matching or a finite sampled computation.

## 4. Arbitrary active-plane complete transport reduces arithmetic but does not solve it

Within any plane, two distinct words differ only on active axes. If the required movers/donor classes/owner slots can be arranged, the new theorem accepts flows between ANY pair of high and low words in that plane, not just Hamming adjacency. Therefore integral transport itself is automatic whenever a lower tuple has total low gap≥total high kernel in each plane, or vice versa for upper (complete bipartite transportation of integer units by elementary greedy fill). There is a useful exact arithmetic test derived without fusing factors. Let P_J=∏_(i∈J)q_i, H_J=Σ_(i∈J)(q_i−1). For an inactive tuple f put R_f=Σ_(w∈plane f)r_w. Then
    Σ_(w∈plane f) G_w = P_J N0−(D0+H_J)R_f−Σ_(f' Hamming neighbor of f)R_f'.
Indeed each owner contribution to active incoming arms stays in the same plane and contributes exactly H_J once; each inactive-neighbor plane contributes one incoming literal arm per actual owner to its corresponding word in f. This is just exact central dimension arithmetic for the REAL unfused factors, not an assumption that their grouping has an ordinary rank theorem.

Thus any genuine own-independent allocation with all displayed plane gaps≥0 at the true lower count (respectively ≤0 at upper), and physically feasible distinct off-plane donor classes, yields actual ordinary rank by the new complete within-plane transfer. The difficult **between-plane mixed signs** and explicit sufficient slot/class construction for arbitrary full sizes still remain. This theorem strictly removes sparse source privacy and adjacency obstacles INSIDE arbitrary active planes, including dense highs, but no all-format claim.

## 5. Replay

New structural replay checks real inactive tags for every core/extra column with multiple active endpoint changes, unique off-plane mover-arm tag and all subset-color class separations and target distances for several mixed alphabets. This is only confirmation of the proved combinatorial structure; no old rank witnesses or tensor computations rerun.

```python
#!/usr/bin/env python3
"""All-order inactive-plane tags and proper-subset donor class checks."""
from itertools import product,combinations
def change(w,D):
    z=list(w)
    for i,a in D.items():z[i]=a
    return tuple(z)
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
qs=[2,3,2,2,3,2,2,2,2,2,2,2]
J={0,1,2};outside=set(range(len(qs)))-J
def tag(w):return tuple(w[i] for i in sorted(outside))
# Sample bounded inactive patterns but exhaust all active starting labels/destinations.
us=[tuple(a)+tuple(b) for a in product(*[range(qs[i]) for i in sorted(J)])
    for b in [(0,0,0,0,0,0,0,0,0),(1,2,1,1,1,1,1,1,1)]]
ct=0
for w in us:
    for dest in product(*[range(qs[i]) for i in sorted(J)]):
        L=[i for i in sorted(J) if w[i]!=dest[i]]
        if not L:continue
        v=change(w,{i:dest[i] for i in L})
        l=3;u=change(w,{l:1-w[l]});f=tag(w)
        cols=[(None,u)]+[(i,change(u,{i:b})) for i,q in enumerate(qs) for b in range(q) if b!=u[i]]
        assert [(i,c) for i,c in cols if tag(c)==f]==[(l,w)]
        for i,c in cols:
            # All possible active expansion subsets, except any replaced active axis.
            M=[j for j in L if j!=i]
            for k in range(len(M)+1):
                for S in combinations(M,k):
                    assert tag(change(c,{j:dest[j] for j in S}))==tag(c)
        members=[u]
        for k in range(1,len(L)):
            for S in combinations(L,k):
                color=0
                for i in S:color^=(i+1)
                spare=4+color
                D={i:dest[i] for i in S};D[spare]=(w[spare]+1)%qs[spare]
                donor=change(w,D);members.append(donor)
                assert tag(change(donor,{spare:w[spare]}))==f
        assert all(hd(a,b)>=3 for a,b in combinations(members,2))
        assert all(hd(a,v)>=2 for a in members)
        ct+=1
print(f"PASS: {ct} multi-active motion classes, entire polynomial inactive tags, one mover arm per plane, donor separation")
```

```
321df242c9d7be13f7da5ec69638d6a4c648aa4285b2e0a5d066a8ae89aff57c  -
PASS: 264 multi-active motion classes, entire polynomial inactive tags, one mover arm per plane, donor separation
```
