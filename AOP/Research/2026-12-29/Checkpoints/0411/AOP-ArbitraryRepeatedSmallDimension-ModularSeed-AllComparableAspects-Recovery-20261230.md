# Arbitrary repeated actual small dimension: every comparable aspect via modular seed arithmetic and recovery

30 December 2026 JST. New arithmetic/assembly candidate. The actual HH bounded deficit source AOP-Certificate-ActualTransverse-HHOnlyPacking-BoundedResidual-ExactGates.md SHA 1c7d53… independently PASS. Its relaxed physical p<q and a>b orientation AOP-Certificate-HHOnlyBoundedResidual-RelaxedPhysicalOrientation-LiteralGates.md independently PASS. Newly frozen AOP-Certificate-HHOnlyBoundedResidual-NoVirtualOrientation-ExactProductWitness.md removes h≤l,m≤k requirement, independent audit pending. This note uses that last relaxation where necessary; do NOT claim general repeated-dimension classification before its audit. Arithmetic below exact. 

## 1. Setup, fixed physical seed, three exhaustive modular cases
Let a,b be the two comparable actual large vector dimensions, initially a≤b, b/a→ρ∈[1,C] fixed. Suppose an actual bounded small dimension g≥2 occurs arbitrarily many times. We will choose a FIXED count ell of those actual g factors, physical product M=g^ell, degree sum w=ell(g−1), C0=w−1≥1. This is NOT binary fusion; certificate HH theorem applies arbitrary fixed genuine physical core with pure curve and true transverse detection. Choose ell large enough so both orientation floor degrees p,q≥max(3,C0+1), p−1>oriented ratio and direct hole margin q≥4(1+1/oriented ratio)+10. Since M grows exponentially and C0 linearly, feasible and fixed. 
Put x=1/(1+ρ)∈(0,1/2]. Exactly one of:
A. infinitely many ell have f={g^ell x}∈(0,1) different from x;
B. f=0 eventually (x is g-adic rational, denominator divides a power of g);
C. f=x eventually (then (g−1)x integer by multiplying one more time).
Indeed if any f=0 remains so, otherwise all f∈(0,1); if not infinitely f≠x then eventually equality. We handle all without assuming density/normality. Choose sufficiently large fixed ell of required case. When transpose actual large axes, oriented limit λ=1/ρ, x_oriented=1−x, fraction of M x_oriented is 1−f if noninteger, or zero if integer. All physical rank/dimension monotone embeddings and permutations literal.

Universal notation oriented widths a',b' after any fixed shift, ratio b'/a'→λ>0. Actual seed lower rank r=floor[M a' b'/(a'+b'+C0)], p=floor(r/a'),q=floor(r/b'), h=r−pa', l=a'−h, k=r−qb', m=b'−k, E=r−lp−mq=h(p+1)−m q=k(q+1)−lp. Need p+q=M−1, p,q≥max(3,C0+1), 0<E≤k and literal graph/packing gates of audited relaxed source. Define Rmax=ceil[2C0(1+1/λ)]+2; choose q≥4(1+1/λ)+10, p≥3, guaranteeing
   Rmax C0(p+1)≤p q C0²
(as Rmax/C0≤2(1+1/λ)+3 and (p+1)/p≤4/3).
If R≤Rmax actual packing reserve and h_gap<C0(p+1), direct holes (R−1)h_gap≤pq C0² holds, NO p≥q easy estimate needed. 

## 2. A: strict fractional case
Choose original orientation when f>x, transpose when f<x. Then in chosen orientation write 	heta_B={M/(1+λ)}, 	heta_A=1−	heta_B. By choice 	heta_B>1/(1+λ). No requirement ≥1/2 here: use no-virtual-orientation audited product witness. All strictly between0 and1. No width shift.
p=floor[Mλ/(1+λ)], q=floor[M/(1+λ)] eventually true actual degrees, p+q=M−1. In limit
 h/a'→θ_A, l/a'→θ_B, k/b'→θ_B, m/b'→θ_A,
 E/a'→θ_A θ_B(1+λ)>0,
 E/k→θ_A(1+λ)/λ<1,
 E/m→(1+λ)θ_B/λ<1+1/λ.
All graph vertex counts linear, k−E linear positive. With gmax=floor((m−pC0)/(C0(p+1))), h0=h−floor(mq/(p+1))−1, E_mix=E−h0(p+1) exact 1..p+1, we have h0/gmax→C0 lim(E/m)<C0(1+1/λ)<Rmax−1. Thus R=ceil≤Rmax. All literal HL/LH gates verified exactly as previous e7cb0839… §2, only using p,q≥3, p−1>λ, all positive counts and E>0, k−E linear:
 n_HL=floor(mq/(p+1))≥1, h≥n_HL+1 (in fact +2), p+1≤m,q≤n_HL+1,mq≥m+n_HL, l−qC0≥R, k−E≥pR,l−R≥q+1,p≤k,(l−R)p≥(l−R)+k−1; last normalized by a' positive θ_B(p−1−λ). Direct holes as §1. r≥a'+b'−1 incident if needed. This gives actual bounded deficit in exact seed. No virtual h/l orientation inferred; invoked separately.

## 3. B: integer-profile case
Choose orientation such that original oriented offset δ_orig=b−λ a≥0 (if original offset negative transpose). Choose M with M/(1+λ) and Mλ/(1+λ) both integer. Fixed p0=Mλ/(1+λ), q0=M/(1+λ), p=p0,q=q0−1. Choose sufficiently large fixed positive integer A, reduce FIRST actual width a'=a−A, b'=b. Same exact dyadic-one-sided proof 9ae917b… §§1–2 works for ANY M with these integer ratios, C0 fixed, any positive λ using direct holes rather than p≥q. For reference
 B'=a'+b'+C0,u=δ_orig+λ(A−C0),v=u+(1+λ)C0,
 H=M a' u/[(1+λ)B'], F=M b' v/[(1+λ)B'],
 h=floor H,m=ceil F.
Choose A large so h,m huge fixed minima, ratio h/m uniformly close to 1/λ even δ_orig bounded; if grows, ratio converges. h/a',m/b'→0, actual p=p0,q=q0−1. Thus E/m uniformly close to (p+1)/λ−q=1+1/λ positive; E=O(m)=o(b') and k~b', so 0<E≤k and k−E linear. h0/gmax≤C0 E/[m−pC0−C0(p+1)] can be made <2C0(1+1/λ) by A large, hence R≤Rmax. All exact graph gates same as 9ae917b… (m,h chosen large enough for constant degree gates, l,k linear), direct holes §1, actual virtual h≤l,m≤k in this case even without relaxation. Width shift reduces real critical by ≤MA; later embed. Choose either orientation at each actual format according to sign of offset, fixed M large satisfying both (p,q) and Rmax margins; A may differ by orientation but fixed finite constants. No width shift depending growing offset.

## 4. C: equality fractional case, boundary HH count
Choose orientation such that δ_orig=b−λ a≤0 (transpose if positive). Since f=x eventually, for chosen M we have (M−1)/(1+λ)=q integer, p=M−1−q=λ q integer, p+q=M−1. Both fractions strictly interior: θ_B=x_oriented=1/(1+λ), θ_A=1−θ_B. Both degree integers stable under fixed shifts; choose M large for §1 gates.
Reduce SECOND actual width b'=b−A, a'=a, fixed A positive to be chosen. δ=b'−λ a'=δ_orig−A≤−A (ratio unchanged). Exact actual r=floor r*, r*=M a'b'/(a'+b'+C0); p,q as above. Positive fractions yield
 E/a'→θ_A θ_B(1+λ)>0, E/k→1, E/m→1/λ.
Need rigorous k−E≥pR despite equality leading. Exact identity from E=k(q+1)−lp and actual degrees:
 E−k=(p+q)r−p(p+1)a'−q²b'.
Using r≤r*, and p=λ q, M=p+q+1, multiply real expression by B'=a'+b'+C0:
 B'[(p+q)r*−p(p+1)a'−q²b']
   = a'(q δ−p M C0)−q² δ(δ+C0).
Check by expansion: a'^2 cancels since (p+q)Mλ=pM(1+λ); a'δ coefficient q, constant a' term −p M C0; remaining −q²δ(δ+C0). Choose A>C0 so δ,δ+C0 both negative. Thus E−k≤−a'q A/B'≤−q A/[2(1+λ)] for large a'. Choose fixed integer A large so q A/[2(1+λ)]≥p Rmax+2. Then k−E≥p Rmax≥pR, strict desired reserve; E positive linear from limiting formula. R bounded by h0/gmax→C0/λ<Rmax−1, direct holes. All other exact graph gates as in strict fractional A: all h,l,k,m positive linear, E positive, h−n_HL linear, p−1>λ ensures residual LH connected. No virtual orientation presumption: if θ_B<1/2, this is exactly the orientation newly allowed by no-virtual theorem. 
Embedding from fixed decreased second width loses at most M A real critical by same derivative/difference inequality. No unbounded size shift, even if oriented δ_orig→−∞, same fixed A works.

## 5. Exact fixed seed lower and growing-factor recovery
All three cases, once physical no-virtual orientation independently validated (not needed for B; needed A/C when h>l or m>k), satisfy actual HH theorem with fixed seed M and true lower rank in chosen subformat. Actual full tangent column deficit ≤C0(p+1)+p q C0² (not curve-only!). Root block-deficiency deletion AOP-Root-ActualTangentBlockDeficiency-DeleteOwners-SeedRecovery.md SHA2c732732… gives true independent lower r−constant; actual fixed-width embedding preserves independence and real critical difference ≤M A (zero A in A). Thus loss bounded constant on ORIGINAL selected actual g-factor seed, regardless sequence offset sign. Choose fixed ell so both orientations margins if switching sign.
Now any growing bounded actual small list (fixed finite set of dimensions≥2) has along a subsequence ONE repeated actual dimension g with frequency→∞, choose fixed seed ell of that type. Remaining bounded actual count→∞; using general multiaxis normalized loss recovery e7cb0839… §4, retained base true lower error recovers <last-added j+1; final two actual binaries when available or one nonbinary otherwise, exact α2 matrix O(D²) bound when W=O(large width), high largest-axis gate otherwise. Thus both critical and all ordinary ranks at full shape, if D_all=o(a), all large aspect ratios in compact [1,C]. No need actual even seed factors or g-adic normality. 
To remove assumption ratio converges and repeated g fixed: suppose infinitely many counterexample formats with b/a∈[1,C], bounded small dimensions, W→∞, D=o(a). Choose convergent ratio subsequence ρ by compactness. Number small factors→∞; finite alphabet gives g with frequency→∞ on further subsequence. Apply exact construction for its fixed limit and that repeated g, along subsequence eventually all independently expected, contradiction. This proves eventual classification conditional on pending no-virtual audit; compactness does NOT supply a uniform effective threshold in C and alphabet, and no numeric threshold inferred here. Fixed W (number small factors bounded), lone binary large-seed exception, and more skew aspect families outside bounded ratio remain separate. 
No new geometric rank inference beyond exact certificate source and prior actual recovery. No H3 Lean or official submission.