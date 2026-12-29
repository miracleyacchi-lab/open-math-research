# Independent-coordinate scalar Loewner difference rank: all nonexceptional parities

Characteristic-zero symbolic theorem, pending independent review. For n≥2 labels and 1≤b<n, choose p_j∈C^b, q_j∈(C^b)^*, and pairwise distinct scalars u_j,ν_j. Consider the square

 (x_T∈C^b)_T ↦ (Σ_{T≠S} d_ST (p_T−p_S) q_S(x_T))_S,
 d_ST=(u_S−u_T)/(ν_S−ν_T).

Here p coordinates are INDEPENDENT of u,ν; this is exactly the scalar channel difference model of the many-large-color proof. There is a full-rank witness for every even n and all b, and every odd n except b=1, b=(n−1)/2, b=n−2. These excluded cases are not claimed here (b=1 odd indeed skew after row/col factors); the theorem is positive in all others, not a classification of failures. This is a nonzero minor proof by exact duality, direct cluster composition, and previously established large-color pole witnesses. No finite random rank experiments enter the proof.

## 1. Normalized quotient and exact dual reduction

Let y_j=(1,p_j) in C^{b+1}, source row B_j=q_j. The quotient by span y_S identifies y_T with p_T−p_S; thus our map is the same exact pole model previously analyzed, but no requirement that second coordinate equal u (or ν). Let k=n−b. When B has rank b, Y columns rank b+1, take P n×k basis of ker B^T and Z n×(k−1) basis of ker Y. The prior full Gale correspondence gives identical kernel with dual dimension b'=k−1=n−b−1, target rows p'_j=P rows modulo own span, source rows z_j=Z rows, weight reciprocal d. Its exact proof used only the two annihilator equalities and nonzero p'_j. Here the only moment condition on Z is Σ z=0 (first Y row ones); no u-weighted condition.

Therefore existence of a full scalar-channel witness at (n,b') implies same at (n,b), whenever b'>0. Use any smaller witness for coefficient reciprocal (swap u and ν), with target vectors normalized (1,p') and arbitrary source rows Z. Intersect its nonzero determinant open with generic full rank of Z, deletion of any one Z row still full rank, and generic full rank of P (possible since n≥b'+1, in this dual n≥b'+2). The relation space ker Z^T then has a vector with every coordinate nonzero: for each coordinate there is a relation with it nonzero by deletion rank, so avoid their finitely many coordinate hyperplanes. Multiply each z_j by its corresponding nonzero weight to get Σz=0; this scales only its dual output block and preserves rank. Choose Y basis of ker Z^T beginning 1 (possible), B basis of ker P^T. This gives true normalized original target vectors, arbitrary independent coefficient u,ν, and exact duality imports full rank. Generic target scaling is harmless if a pre-existing dual witness has arbitrary nonzero P rows: choose linear functional nonzero on all, make it first coordinate, normalize each row; scaling p'_m only rescales its source block and not the target quotient span. This permits importing the earlier full-dual witness directly.

## 2. Direct base and exact cluster concatenation

At n=b+1, choose y_j a normalized basis and any b of q_j independent (circuit), then each target sees b distinct other vectors as quotient basis, and every source sees b other q's as independent forms. Every off-own coefficient d nonzero. Zero outputs force all scalar edge contractions zero, then every source zero. This direct proof includes odd n.

If full rank witnesses exist for (n_1,b),...,(n_l,b), all n_i≥b+1, combine them into n=Σ n_i. Use their own p,q in each package. Shift u's by distinct package constants to ensure all globally distinct without changing internal differences. Set ν_j=package mean+ε times its original ν_j, different means. Multiply the actual matrix by ε; at ε0 cross-package entries vanish, internal coefficients are exactly original d; leading block diagonal invertible. Finite ε gives actual distinct ν and full rank. No common p coordinate constraints. This is a complete concatenation lemma, not a count heuristic.

## 3. Previously proved seed imports for two odd boundary families

For any b≥2, n=2b+3, take k=b+1,F=2,g=1 in AOP-Loewner-One-Large-Color-Arbitrary-Remainder.md. That note constructs the FULL DUAL matrix of dimension k−1=b on t=Fk+1=2b+3 labels (not merely the original h rank), with actual nonzero p and z and distinct scalar parameters after perturbation. Its coefficient is E=(λ_m−λ_j)/(a_m−a_j), a Loewner difference. Normalize target p by generic basis/row scales as §1, obtaining exactly our scalar map. No coupled second-coordinate constraint here. Thus all n=2b+3 seeds established, even b as well.

One extra seed (n,b)=(11,3): take k=4,t=11=2k+3,F=2,g=3,r0=1 in the full Gale incomplete-cluster theorem (AOP-Reverse-Core-Loewner-Gale-Duality-Width-Reduction.md, Addendum III). Its improved sufficient condition for g=k−1≥2 is F≥r0+1=2, exactly here. Its actual full dual dimension k−1=3 and normalization give the required seed. (This seed could also have an independent explicit finite rank certificate, but not needed.) All imported matrices were mathematically proved in their respective notes; retain independent-audit status.

## 4. Induction covering the complete nonexceptional domain

Induct on b, and for each b on n. For b=1 and even n, concatenate 2-label bases; odd n excluded. Generally n=b+1 direct.

Even n: if b+1<n<2b+2, dual b'=n−b−1 is positive and strictly smaller than b (equality would n=2b+1 odd), hence known at even n. If n≥2b+2 and b odd, split off b+1 even direct, remaining even≥b+1 smaller n. If b even and n=2b+2, split into two direct b+1 groups (each odd but direct). If b even and n≥2b+4, split off b+2 even (known smaller n), remaining even≥b+2 smaller n. Concatenation proves every even case.

Odd n, b≥2 nonexceptional: if b+1<n<2b+1, dual b'<b still nonexceptional (b'=1 iff b=n−2; self-dual or upper exception similarly excluded). If n=2b+1 excluded. If n>2b+1 and b even, split odd direct b+1 plus even remainder n−(b+1)≥b+2. If b odd≥3 and n=2b+3 use §3 seed. If b=3 and n=11 use §3 extra seed; if b=3,n≥13 split known 9-label seed plus even remainder≥4. Finally if b odd≥5 and n≥2b+5, first group n0=b+4 odd, whose dual width n0−b−1=3 strictly smaller and nonexceptional because n0≥9. It is therefore full by induction; even remainder n−n0≥b+1 already full. Concatenate. All nonexceptional integers exhausted; no arithmetic branch hidden.

## 5. Application to the many-large-color channel reduction

For difference model with r0 small colors, F polynomial channels, g large coordinates, whenever g can be written as Σ_{a=1}^F b_a with 0≤b_a<r0 and every positive b_a in the above proven domain for n=r0, choose channel a of size b_a. Each scalar-channel matrix can be made full by this theorem. Its witness is a nonempty polynomial rank open on the unrestricted common u_S,ν_S and independent p,q choices; hence all channels simultaneously full on a common open (no requirement convenient clustering values match). In F×g P_S,Q_S support each row only on its channel indices, giving direct sum. The already proved actual nonconstant-z/p deformation and exact Gale scaling then give full original Loewner pole. In particular for EVEN r0 every 0≤g≤F(r0−1) follows, with r0≥2; for ODD r0 use the explicit allowed sum set excluding three sizes. This is still finite constructive for each parameter, not an all-g theorem if capacity fails or partition absent. Adjacent h−1 physical ranks separately as earlier e=0 corollary; arbitrary partial widths not automatically assumed.
