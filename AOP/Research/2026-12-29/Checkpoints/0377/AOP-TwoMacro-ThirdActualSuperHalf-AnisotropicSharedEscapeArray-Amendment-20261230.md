# Structural anisotropic improvement: one shared small-axis mixer escape array

30 December 2026 JST. Exact amendment to AOP-TwoMacro-ThirdActualSuperTwoThirds-AnisotropicCombinedConnector-AllQBand-20261230.md (SHA256 c90f7e76e0bee7a7972814bfe4c7772705709e2ffdeaa7324bd6a8daacf79c5a). Keep original source unchanged. Candidate, independent audit needed. All previous proof holds with strictly weaker growth t²/S→∞, not t³/S²→∞, after replacing the private multi-square free-array assignment and the first-line incidence bound as follows. No other factor-axis fusion or geometry modification.

## 1. New actual free-array assignment

Use exactly the anisotropic base/centers/local width D∈[αt,2αt], q∈[Qmin S²,Qmax S²], c≤ceil(S/D)+1=Oα(S/t), and nV=cS−g distinct actual baseline modifier owners of original §§1–4. For each modifier its fixed reserved parent coordinates (y_j,z_j) in macro axis2 and small axis3 come from its actual center. The special changed first macro coordinate x_j remains freely assignable in private unreserved alphabet X of size m_X≈μ S. Original center code §2 gives ≤2Jt0/m+2=O(αt)+2 modifiers at any fixed parent y. Since t≤S+1 and α is sufficiently small depending fixed μ, this is <m_X eventual.

Order all modifiers consecutively by equal y_j; assign x_j cyclically from X in that order. Therefore each group of equal y has distinct x, so (x_j,y_j) globally distinct, and every x receives ≤G=ceil(nV/m_X)=Oα(S/t) modifiers. For each fixed x assign distinct integer color 1,…,G to its received modifiers. Thus (x,color) distinct globally, and for each color at most m_X modifiers. Unlike original §4, share ONE small-axis special unreserved Z array among ALL colors, of length L3=floor(α t) (if needed take smaller fixed fraction α to fit; L3→∞). Choose L2=ceil((g+1)/L3)=Oα(S/t). Each color receives a disjoint macro2 unreserved Y array of length L2. These disjoint Y arrays together require G L2=Oα(S²/t²)=o(S), enough actual macro2 reserved special space. Shared Z array length αt fits with other required small-axis alphabets by fixed α small. All special alphabets remain disjoint original reserved, normal escape, final and marker alphabets. These resource inequalities follow from t²/S→∞ alone.

For actual modifier j, use the free vertices
  (x_j,Y_color,p,z_j), (x_j,y_j,Z_l), (x_j,Y_color,p,Z_l).
The first and third patterns are distinct globally for different j by (x,color), disjoint Y arrays, and within a modifier by p,l. The second pattern is distinct globally for different j by (x,y), even though Z shared. The three patterns never meet each other because reserved vs unreserved y,z coordinates differ, and all have ≥2 unreserved tag coords, so not original marks or source arms. Other normal escape switches are disjoint since their first macro escape alphabet is separate. The prescribed ZERO crosses/unused diagonals and routed diagonal vertices are physically distinct. Thus the original genuine pure modification and quotient relation hold exactly:
  e_xj ⊗ (e_yj + Σ_p τ_j^p e_Ycolor,p) ⊗
           (e_zj + Σ_l τ_j^(L2 l) e_Z_l) ⊗ fixed address,
with distinct positive τ_j. Use p from 0..L2−1,l from 0..L3−1; diag exponent p+L2 l, exponent0→V_j, i=1..g→A_i, others ZERO. The physical normalized original modifier arm is V_j+Σ_i τ_j^i A_i. This changes only the single actual private arm at u_j. No abstract label motion. All triangular radial basis, generalized Vandermonde and combined exterior rank arguments unchanged.

## 2. Updated exact anisotropic router bounds

We retain all path/line cap definitions and choices in original §6, but update special-vertex frequencies for shared Z.
- Fixed first macro special x has ≤G modifiers, each g+1≤S routed diagonals. Thus Oα(S²/t)=o(α S t).
- Fixed second macro special Y label identifies its unique color, at most m_X≤O(S) actual modifiers, each ≤L3≤αt diagonals. Thus O(α S t).
- Fixed small special Z_l is shared by all nV=Oα(S²/t) modifiers, each ≤L2=Oα(S/t) diagonals. Thus Oα(S³/t²)=o(α S²).
- Crucial first designated line bound: all special paths have fixed i=macro1,j=macro2,k=small. For fixed (x_j,Z_l) there are now ≤G possible modifiers (not one), each ≤L2 routed diagonals. Hence Bfirst_special ≤G L2=Oα(S²/t²)=o(S). It still adds only a vanishing term to original Bfirst=O(α S)+o(S). First lines never vary small axis.
- Normal sources unchanged. Extra A_i target frequencies fixed macro Oα(S²/t)=o(α S t), fixed small Oα(S³/t²)=o(α S²), path count overhead Oα(S³/t)=o(α S² t). All follow from t²/S→∞.

Thus every leading large-constant cap of original router remains uniform with coefficients independent of t and c; choose α first and sufficiently small, then S large with t²/S→∞. All fixed-plane W_B/W_C and regular-line C_small/C_big scales unchanged. The exact greedy x/y exclusions, source safety, P4 strong collision separation, and graph pure radial basis remain literally as in original §6. No need new path pattern or artificial direction.

## 3. All other inequalities use only t²/S→∞

Original center §2: c/t=Oα(S/t²)→0, cS/(S t)=Oα(S/t²)→0, enough connector private stars and baseline modifiers/dedicated. AP-free small e2: J=O(S/t), J²/m=O(S/t²)→0 for actual greedy 3AP avoidance. Small e2 macro plane source bound J=O(S/t)=o(αt). Reservoir assignment C_fill=Oα(S/t)=o(S), actual unreserved private Θ(S) arms available. Final target n_C→∞ and K fixed. Other estimates use t→∞, S/t²→0, none t³/S² after the above two substitutions. The original full combined Vandermonde row family and local split c≤ceil(S/D)+1 apply identically.

Consequently, under the full original candidate geometry and this amendment: for every fixed ε,Qmin,Qmax>0, two actual core axes ≥εS and distinct actual third axis t with t²/S→∞ suffice for ALL fixed q∈[Qmin S²,Qmax S²], p=N−q, expected actual ordinary rank for EVERY appended width d≥1. Both signs, not just one critical. No claim t=O(√S), no claim q=o(S²) or beyond this positive constant-density band, and no fusion of smaller factors.