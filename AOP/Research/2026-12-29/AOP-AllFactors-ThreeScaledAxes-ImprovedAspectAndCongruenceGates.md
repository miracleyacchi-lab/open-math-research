# Three scaled axes: stronger uniform aspect gate and exact phase classes

Status: new elementary strengthening of root-checked ThreeScaledAxes-LargeFixedProduct, using actual grouped-basis tangent theorem and known three-factor lower theorem in place of BC far-gap for base k+2. Independent review requested. All ranks on stated asymptotic families/phase classes only. H3 Lean not involved.

Fix constant vector dimensions list (nonempty) product C and projective sum S0. Fix positive rational u≤v≤δ, three scaled vector dimensions un,vn,δn integral. Write A0=u+v,D0=A0+δ,P=uv, K=CP/D0, B=S0−2. Choose δn as last axis, base N=C P n²,S=A0 n+B. At both critical p=A=r, k=floor(r/(δn)), H=r−k δn. All prior partition (P) and penultimate room arguments of ThreeScaledAxes-LargeFixedProduct only require K>0, not K>2A0 (room leading coefficient C P δ/D0>0; one/two scaled-side partitions as proved). True new goal: base k+2 independence and more precise occupancy threshold.

## 1. True base lower independence with ≥2 fixed factors

Assume fixed list has at least two axes, hence C≥4 and S0≤C/2. Proof by induction on factors: for two dimensions a,b≥2, (a−1)+(b−1)≤ab/2 equivalent (a−2)(b−2)≥0. Appending f≥2 preserves sum bound since C≥4 ⇒ C/2+f−1≤Cf/2.

Study genuine base (fixed factors, un,vn), choose vn as grouping axis. Put total target r'=k+2=K n+O(1). Distribute r' marks as evenly as possible among vn genuine basis slices, occupancy s=floor/ceil(r'/(vn))=O(1). Let α=K/v=C u/D0≤C/3 (<C/2); for sufficiently large n each s≤C−S0, since ceil of α+o(1) ≤floor(C/2) or ceil(C/2) as appropriate (C≥4 and actual α≤C/3; in particular C=4 gives s≤2, C=5 would be impossible with ≥2 fixed factors). More formally α strictly below integer C−S0≥C/2, so ceil(r'/(vn))≤C−S0 eventually. Also s≤un.

In Y0=(fixed factors, un), exact low-rank tangent formula for genuine rank s≤min(un,C) gives τ_Y0(s)=s un+s min(S0,C−s)=s(un+S0), by independent selected last vectors and genuine projected core tangents (prior accepted arbitrary-factor grouped-basis low-rank formula). Hence all these s actual affine tangents independent. The complete grouped-basis rank formula in base is sum over vn slices of min(C un, r'−s+τ_Y0(s)), by adding all foreign generic pure lines to each slice up to its ambient. Here r'−s+τ_Y0(s)=r'+s(un+S0−1). To ensure no truncation it suffices s≤(C un−r')/(un+S0−1). Right tends β=C−K/u=C(u+δ)/D0. β−α=Cδ/D0≥C/3≥4/3>1. Every s≤α+1+o(1) strictly less than β eventually. Thus actual rank =r' vn+r' (un+S0−1)=r'(S+1), exactly independent. This proof is valid for all C≥4 with ≥2 fixed axes and any fixed ratios here, no BC condition. All generic opens intersect as usual.

## 2. One fixed factor C (actual three-factor base)

If r'=k+2≤min(vn,C un−(un+C−2)) for large n, the same accepted exact low-rank formula directly gives full affine tangent independence. This holds whenever α=C u/D0<1, because K/u=C v/D0<C/2≤C−1 (strict C2 too).

For C≥3 and α not small, use independently accepted explicit three-factor lower rank theorem AOP-FarRanks-Odd-ThreeFactor-Mixed-Block-Lower.md: for sufficiently large n, sorted C≤un≤vn, genuine independent rank vn floor(C un/(C+un+vn−2)). Set z0=C u/A0, lim floor bounded below by z0−1, and by floor(z0) eventually when z0 not integer. Thus sufficient **strict** phase-independent base gate
  α < z0−1  (if z0 integral),
  α < floor(z0) (if z0 nonintegral).                            (base)
No assumption of unknown 3-factor generic critical rank. Under K/A0>3/2, this gate always holds: α=(K/A0)(A0/v)>3/2; z0=(D0/A0)α≥(3/2)α>9/4 since δ≥v≥A0/2. Also α≤(2/3)z0. If z0 noninteger≥2 then floor z0>(2/3) z0 (for 2≤z0<3 floor2; for z0>3 use z0−1). If z0 integer≥4, z0−1>(2/3)z0. Exceptional z0=3: α≤2, equality only δ=A0/2 ⇒ u=v=δ, then K/A0=α/2=1, contrary >3/2. So α<2=z0−1 there too. This covers all single fixed C within new uniform aspect gate.

## 3. Improved uniform all-residue threshold

Use the accepted no-width double-occupancy proof's **more precise per-present-high-v conditions**: v=1 requires k≥κ1=S−σ; v=2 requires k+1≥κ2=2S−σ; true base k+v independence and penultimate room, partition (P), as already established. For H≤d/2 choose all high excess=1, #high≤#low, true uniform maximum-rank motion (one-excess original). For H>d/2 choose double occupancy for H′=ceil(H/2)≤d−H′; both v≤2 handled. At critical p=dX+O(1), X=N/(S+d), so H=d(X−k)+O(1), σ=S(X−k)+O(1), and σ/S−H/d=O(1/n). Hence if H>d/2, σ≥S/2−O(1), and k+1≥2S−σ eventually whenever K/A0>3/2. If H≤d/2, k≥S suffices, true under same gate. Sign-compatible grouped states outside 1≤σ<S unchanged. With §§1–2 exact base k+2 independent, both criticals and all ranks proven whenever
  Cuv > (3/2)(u+v)(u+v+δ).
For equal three scaled axes this is C>9, improving previous C>12, including single fixed C. No assertion on equality boundary.

## 4. Exact congruence/phase improvement beyond uniform C threshold

For any fixed rational aspect, expand exactly
  X=CP n²/(D0 n+B)=K n−KB/D0 + KB²/[D0(D0 n+B)].
Remainder O(1/n) nonnegative for large n. On each admissible arithmetic progression of n modulo a common denominator of K and KB/D0, θ=frac(K n−KB/D0) is fixed rational in [0,1). At both critical ranks k=floor(X) eventually: floor rounding before division by integer d preserves floor; ceil can increase only if frac(X)>1−1/d, impossible on each fixed θ<1 and nonnegative small remainder. Thus H/d→θ, σ/S→θ. For any progression satisfying exact genuine base independence (§1 or §2), if
- 0≤θ<1/2 and K/A0>1−θ, use one excess when in middle σ (H≤d/2 eventually);
- 1/2<θ<1 and K/A0>2−θ, use double excess;
- θ=1/2 and K/A0>3/2, either as needed,
then every rank expected eventually. These strict inequalities automatically imply the exact integer per-present-high-v gate for both criticals, independent of floor/ceil. Sign-compatible states direct. No claim about equality or other progressions.

Examples with equal u=v=δ=1, θ=frac(C(3n−B)/9), K/A0=C/6:
* C9 arbitrary constant factor list: θ=0 all n, ratio1.5>1. At least two fixed factors use §1, single C9 use §2 (z0=4.5, α=3<floor 4). Thus **all n sufficiently large**.
* Three fixed binary axes C8,S0=3,B=1: θ classes {1/9,7/9,4/9}; ratio4/3 >1−θ for two low phases, >2−7/9=11/9 for high phase. Actual base §1. Thus (2,2,2,n,n,n) all ranks eventually (not just C>9).
* Fixed factors (2,3), C6,S0=3,B=1: θ=1/3 all n, ratio1>2/3. Base §1. Thus (2,3,n,n,n) all ranks eventually.
* Single fixed C7,S0=6,B=4: θ=8/9,2/9,5/9 for n≡0,1,2 mod3; ratio7/6 satisfies first two, not last. Base §2 z0=3.5, α=7/3<3. Thus first two progressions all ranks eventually, NO claim last.
* Single fixed C5,S0=4,B=2: θ for n≡0,1,2 gives 8/9,5/9,2/9; ratio5/6 satisfies only last (5/6>7/9). Base §2 z0=2.5, α=5/3<2. Thus last progression all ranks, other two unresolved by this.
* Special perfect (3,n,n,n): C3,B=0, X=n exactly, critical r=n² exactly and H=0. Base grouping bn=n marks r'=n independent from exact low rank formula with other dims 3,n, since n≤3n−(n+1)=2n−1. Actual grouped slice q=kS=2n²? q in base N=3n²,p=n² gives 2n², S=2n,k=n, so direct expected. All ranks for n≥3, no asymptotic needed (previous known grid families may already cover it).
* For C4 fixed (2,2), n multiple3: C4,B=0 and X=4n/3 integer, critical r=4n²/3 perfect H=0; base §1. Other phases θ=1/3,2/3; strict phase criterion fails (first equality, second too small); need separate true transfer, not inferred.

This improves exact three-scaled quantitative coverage significantly, but C2 generally and some other progressions still unresolved. Prior low-k multi-system/actual star work may complement, not assumed here.
