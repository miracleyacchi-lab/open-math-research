# Binary-last small-e exact central transfer via actual joint Hessian Grassmann construction

Status mathematical proof candidate for independent audit. Extends irreducible e=1 pencil terminal, but distinct actual geometry. Base Y=Segre d×b×c, affine tangent S=d+b+c−2, L=S−1, W dimension N=d b c. Assume known true pure tangent independence up to g=floor(N/S) and fill at max needed (available min161 balanced base). Actual odd adjacent p=2k+1 of binary-last, high h=k+1, low k, mixed e=N−p−kL>0, κ=L−e>0, Δ=e+1, m=b+c−2. Assume
 t=Δ+1,
 d ≥ t+tΔ=(Δ+1)^2,
 d ≥ Δ+1,
 m ≥ (t−1)Δ=Δ²,
 g−k+1 > tΔ,
 and 2e≤L.
Then actual central one-owner maximal transfer min(κ,e)=e. In particular for d→∞,d=o(b),b≤c,c/b→fixed finiteρ≥1, g−k∼N/[S(S+1)]∼ρ d/(1+ρ)^2, so these hold for Δ suitably small constant×√d. No aspect slow growth restriction. For this small e usually literal upper adjacent sign; no claim κ-small lower or all odd states.

## 1. Central tangent and actual fixed-subspace stationary lemma

Use exact binary-last central reduction AOP-LoneBinary-BinaryLast-IrreduciblePencils-CentralJointBound.md §1: old A',B each k generic, central extra high a; D_A=T_A'+P_B,D_B=T_B+P_A' each codimΔ, both projections central tangent map onto. The actual one-owner relation projection identifies K_high≅T_a∩D_A; target C=W/(D_B+C a). Joint map Y→P^e×P^e of H_A=D_A^⊥,H_B=D_B^⊥ has projective differential rank e+actual central transfer rank, because first quotient onto and its kernel modulo radial exactly T_a∩D_A. It suffices construct true generic old A',B whose two linear systems' joint rational map is dominant (then generic differential2e char0). No independently generic H_A,H_B assumption.

We use exact stationary lemma conditioned on a fixed actual pure point z: for a fixed E dimension δ in W/T_z, if δ<g−k+1 then span of k−1 other generic true projected tangent spaces avoids E. Proof fixed T_z, by homogeneity true direct tangent sums up to total g imply other generic projected tangents direct through g−1 (each dim S). Generic rank f(s) of their image modulo E has nonincreasing increments by submodularity: compare two sets of s actual generic points sharing s−1 generic points, inequality f(s+1)−f(s)≤f(s)−f(s−1). Thus intersection dim sS−f(s) nondecreasing increments, integral. If positive by s=k−1, at least one positive increment then every later≥1, giving intersection dim at g−1 at least g−k+1>δ, contradiction. Valid for fixed E in quotient by actual T_z and all true direct generic other tangents; no large osculating subspace bound used.

## 2. Fix common B,C and build small actual quotient arrangement

Write vector factors A,Bfac,Cfac dims d,b,c. Fix nonzero coordinate vectors b0,c0. Choose t independent actual A vectors a_i, i=1,...,t, and A0 subspace dim tΔ disjoint from their span (d≥t+tΔ). Choose δb outside line b0, fixed. Let E1=A⊗b0⊗c0 dimd. Choose complements Brest to b0 and Crest to c0, δb∈Brest. Let V_arm=(Brest⊗c0)⊕(b0⊗Crest) dim m. Actual tangent at z_i=(a_i,b0,c0) is T_i=E1⊕(C a_i⊗V_arm). Define fixed Etest=A0⊗δb⊗c0 dim tΔ, raw disjoint every T_i. Fix A_- of k−1 generic base points (avoid all fixed configurations). Set
 V0=W/(T_{A_-}+E1),
 U_i=image(C a_i⊗V_arm)⊂V0.
Each U_i dimm because T_{A_-} independent of fixed T_i by true k tangent independence (conditioned z_i). Etest projects injectively to V0 and is disjoint from every U_i: apply stationary §1 after quotient by T_i to image of Etest, size tΔ<g−k+1, implies Etest∩(T_{A_-}+T_i)=0. Denote its same-dimensional projected subspace E⊂V0. For i≠j, raw a_j⊗V_arm disjoint T_i (independent A_i,a_j), choose any fixed δ=(t−1)Δ-dimensional part of it (δ≤m). Its image in W/T_i avoided by T_{A_-} via same stationary (δ<tΔ gap). Hence at least δ new independent dimensions modulo U_i after actual quotient, i.e.
 dim U_j−dim(U_i∩U_j)≥δ.
All these finite nonempty open properties on generic actual A_- simultaneous. Note large total E2 not required; only tΔ small mixed derivative slice.

## 3. Actual Grassmann dominance of common Q0 by varying B radials

For fixed generic A_-, fixed E1, vary B of k actual generic pure points. Their radial images independent in V0 (simple pure span and enough dimension). Define Q0=(T_{A_-}+E1+P_B)^⊥ ⊂V0*, dimension
 N−(k−1)S−d−k = Δ+S−d = m+Δ.
Claim ACTUAL Q0 generic Grassmann plane of that dimension in V0*. For each b_j among B, true T_{A_-}+T_{b_j} (k points) independent; together E1 still direct because full fixed T_i plus k generic tangents independent (k+1≤g). Other k−1 actual B radial lines generic fill complement since dimension kS+d+k−1=N−Δ+d−1≥N by d≥Δ+1. Thus T_{b_j}+T_{A_-}+E1+P_B=W nonempty actual rank-open for each j, simultaneous conditional generic A_- (all points can be chosen generic with fixed E1). Differential of span map of k independent pure radial images into Gr(k,V0) is onto: vary individual actual point's tangent, its projection onto V0/P_B onto by last equality; independent labels give each row of Hom(P_B,V0/P_B), actual tangent to Grassmann. Hence map dominant. Dual Q0 generic as claimed. This is only one actual Grassmann, no assumption independence of H_B.

## 4. Generic Q0 yields jointly independent actual H_A Hessian restrictions across candidate old z_i

For old A'=A_-∪{z_i}, H_A^{(i)}=(T_{A_-}+E1+C a_i⊗V_arm+P_B)^⊥ = Q0∩U_i^⊥. This has dimension Δ generically (codimension m inside Q0). We prove their restrictions to E are collectively independent (tΔ-dimensional) for generic SINGLE Q0.

Each U_i^⊥→E^* restriction onto, since E∩U_i=0. Choose Δ vectors in each U_i^⊥; on product of these vector spaces, a nonempty rank-open has ALL tΔ E restrictions independent (lift any independent basis of E^*). Also for every fixed i, all (t−1)Δ vectors selected from other U_j^⊥ can have their restrictions to U_i independent simultaneously: res_{U_i}(U_j^⊥) dimension dim U_i−dim(U_i∩U_j)≥δ=(t−1)Δ by §2, so in each family choose successive vectors independent from all prior, total≤δ. Each such rank condition nonempty open on same irreducible product; intersect finitely along with E independence. Let H_i span selected Δ vectors, Z=sum_i H_i dim tΔ. Then Z∩U_i^⊥=H_i exactly (all other restrictions independent). Extend Z to Q0 candidate dim m+Δ by adding m−(t−1)Δ dimensions. In V0*/Z the subspace (U_i^⊥+Z)/Z has codim m−(t−1)Δ, so a generic added subspace of this dimension avoids it, all i finite opens. Thus Q0∩U_i^⊥=H_i and all E restrictions jointly independent for at least one Q0. Minimal intersection dims and joint evaluation rank are open on Gr(m+Δ,V0*), so actual Grassmann dominance §3 implies they hold for generic actual B. This constructs the joint restriction explicitly, not independent projected marginals.

Identify Etest with A0 via fixed δb,c0. Then for each old candidate z_i, W_i⊂A0* span of actual mixed Hessian rows f(−,δb,c0) restricted A0 for f∈H_A^{(i)}, dimΔ, and direct sum across t by above.

## 5. Compare the ACTUAL correlated second system and get joint dominance

For fixed actual generic A_-,B chosen as §4, let
 \widehat H_B=(T_B+P_{A_-})^⊥ dim Δ+1
(actual pure T_B plus k−1 generic simple marks independent by count). Restriction of this space to E1≅A injective rankΔ+1: T_B+E1 direct (pure T_B+fixed T_i independent), and other k−1 A_- simple marks fill because kS+d+k−1≥N, finite generic rank opens compatible A_- and B. For old A'=A_-∪{z_i}, H_B^{(i)}=\widehat H_B∩{f(z_i)=0}, dimΔ for each fixed i (actual simple independence, conditioned fixed pure z_i and generic A_-,B). Its rows on central A fiber at b0,c0 rankΔ, contained in the SAME U_B=restriction \widehat H_B to A*. Let U_{B,0}=U_B|A0 dim≤Δ+1. Since W_i direct sum, sum_i dim(W_i∩U_{B,0})≤dim U_{B,0}≤Δ+1=t. Thus some i has intersection≤1. This uses actual correlated U_B, no independence needed.

Fix this old A' with z_i, retain actual B. Consider central variable A fiber at b=b0+ε δb, c=c0. For f∈H_A^{(i)}, trilinearity and f annih E1 imply row f(−,b0+εδb,c0)=ε f(−,δb,c0) exactly. Normalize these Δ rows by ε (nonzero) for projection rank. H_B^{(i)} rows at ε→0 approach their actual independent Δ rows on E1. The normalized first row span restricted A0 is W_i, injective restriction (dimΔ), whose intersection with U_B|A0≤1. Therefore FULL first row span in A* intersects actual H_B E1 row span in dimension≤1: any intersection injects to A0 within W_i∩U_B|A0. Combined limit row rank≥2Δ−1, persists at generic nonzero ε. Both individual ranks Δ.

For two projective linear maps from P(A) to P^{Δ−1}×P^{Δ−1} with row spaces Δ each and intersection≤1, their joint map is dominant: if disjoint, combined linear evaluation surjects, realize arbitrary projective pairs; if intersection one common linear row, choose target open where corresponding values nonzero, rescale both projective representatives to match this common value, then combined evaluation surjects onto exactly consistent pairs (rank2Δ−1). Thus on this actual central A fiber joint map H_A,H_B dominant, so full Y joint rational map dominant. At some central points on fiber tangent independence may fail because shared c0 with old z_i; this is NOT assumed for Schur witness. Dominance implies generic central a on full Y has differential rank2e, and generic pure tangent/local exact rank opens (actual independent old sets with fixed one point z_i) intersect that open. Then §1 actual central transfer rank e exact. One actual owner's physical binary velocity suffices at resulting grouped witness, expected rank original. 

This proves stated small-e scope. In asymptotic comparable macros d=o(b), g−k=N/[S(S+1)]+O(1)∼ρ d/(1+ρ)^2 via actual p near 2N/(S+1), so choose Δ² suitably below positive constant d to satisfy tΔ gap and d≥(Δ+1)^2. No slope/radix/width restriction. Not all Δ, not lower κ-small, no Lean. Independent audit requested.