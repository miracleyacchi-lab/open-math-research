# Many-large-color nonconstant-z pole repair and a smaller difference-model reduction

Characteristic-zero symbolic result, pending independent audit. Let k≥3,t=h+k=Fk+g, F≥2,1≤g<k,r0=k−g. For every g≤F the actual full reverse-core h-slot Loewner pole square has a witness, even with arbitrarily large r0. (g=1 also has the independent previous proof.) More generally the exact leading residual reduces to a matrix difference model below, giving a recursive construction when specified smaller full poles exist. No arbitrary g>F assertion is made without those rank conditions. Mathematical proofs, not Lean.

## 1. Physical p-color split and nonconstant z

Use k p-colors, g large L of F+1 labels, r0 small S of F labels, initial p_m=e_color. Let ζ_a be k-vector circuit in C^{k−1} sum0 any k−1 independent. Small z_j=ζ_S. At each large label m∈L choose

 z_m=ζ_L+η Σ_{T small} v_{L,T}(m) ζ_T,

where v_{L,T} are arbitrary scalar sequences on its F+1 labels. λ_j=λ0+δ ν_S constant within small color S, ν distinct; all large λ_m generic distinct different from λ0. All a_j distinct nonzero. Set E_mj=(λ_m−λ_j)/(a_m−a_j) symmetric. Large-large square E submatrices may be assumed invertible simultaneously: for each disjoint pair choose constant different λ to witness Cauchy, intersect nonempty opens in large λ,a, perturb distinct. Ignore Gale moments until final row scaling.

At coordinate p, source large L uses ζ_a,a≠L basis. For each small target T, ζ_T component solves F×(F+1) C_{T,L} kernel k_T^L (matrix rows target T, cols source L, entries E), Cauchy full row at δ→0. All remaining target groups L' large give square invertible E equations for their own ζ_{L'} source components, with extra terms from known small ζ_T coordinates due v perturb. Thus solve those large components uniquely, no other constraints. Kernel of this block has exactly r0 scalars indexed T, with small source component equal to k_T^L; other components analytic in η,δ and zero at η=0. The actual K_L frame chosen by these parameters.

For each small source S, write coker in ζ basis excluding S. Its target large L coefficients α_L obey

 C_{S,L} α_L = W,   W=η Σ_{L'} C_{S,L'} diag(v_{L',S}) α_{L'},

because z_{large} has own large coefficient 1 and subtracts η v_{L',S} from EVERY large direction after eliminating ζ_S by circuit. Use right inverse R_L of C_{S,L} and normalized kernel k_S^L, both regular near δ=0. Put α_L=b_L k_S^L+R_L W. Then solve the common W equation:

 [I−η Σ_{L'} C_{S,L'} diag(v_{L',S}) R_{L'}] W=η Σ_{L'} b_{L'} C_{S,L'} diag(v_{L',S}) k_S^{L'}.

Matrix tends to I, so regular; b_L are arbitrary g coker parameters. For each small T≠S, remaining coker coordinates solve the exact square Cauchy block δ(ν_S−ν_T)H_ST, H_ST rows S cols T entries 1/(a_s−a_t):

 α_T=−η/[δ(ν_S−ν_T)] H_ST^(-1) Σ_L C_{S,L} diag(v_{L,T}−v_{L,S}) α_L.

Hence source S has full column rank (coker g), no further residual. At η=0, the coker vector indexed L' has α_L=0 for L≠L', and α_L'=k_S^{L'}. These limits remain regular for large targets as δ→0. Total initial kernel and coker both g r0.

## 2. Exact dominant p-deformation residual

For each large label m in L move p_m by ε Σ_{S small} c_L^S(m) e_S. Small p and all z remain fixed. Derivative from kernel (T,L) into small-output S at small target group T≠S is EXACTLY C_{T,L} diag(c_L^S) k_T^L, as the small ζ_T source component is exact and other small target components zero. At target S it is removed by own quotient. At large targets derivative may include other components and own quotient correction, but all these are regular in η,δ (large-large E and pivot data regular). Since α_L coker coordinates regular, upon scaling residual by δ/η for fixed finite η and taking δ→0, all large target contributions vanish. The singular small-coker coordinates just computed give the dominant residual. Then let η→0; for each pair S≠T the block of g×g large indices L',L becomes (at δ0 C,k)

  M_ST(L',L) = −1/(ν_S−ν_T) · [C_{S,L'} diag(k_S^{L'})(v_{L',T}−v_{L',S})]^T H_ST^(-T) [C_{T,L} diag(k_T^L)c_L^S].

Diagonal S=T blocks zero in this scaled limit (no target S component). These are all entries, including cross-large couplings; derivation via actual coker solve handles them simultaneously. If this M invertible, choose finite nonzero η with proper δ-residue invertible, then finite nonzero δ making actual ε-derivative invertible, then finite ε by Schur rank repair. No simultaneous incompatible singular parameter choices.

## 3. Exact polynomial realization and Cauchy anti-diagonal pairing

Choose small-color root sets to be roots of V_S(x)=x^F−u_S, distinct nonzero u_S, hence all roots across groups distinct nonzero. Large a avoid all these roots. At δ0 C_{S,L} is weighted Cauchy Λ_m/(a_m−a_s), Λ_m=λ_m−λ0. With V_L monic polynomial of large labels, kernel formula

 k_S^L(m)=V_S(a_m)/(Λ_m V_L'(a_m))

as proved in one-large note. From partial fractions V_S/V_L, moments M_j=Σ Λ_m k_S^L(m) a_m^j for j<F depend ONLY on V_L, not u_S (u_S first appears at x^(−F−1) in expansion). For 1≤r≤F, C_{S,L}diag(k_S^L)(a_m^r)_m is evaluation at a_s of monic polynomial of degree r−1 whose coefficients are these moments M_0,...,M_{r−1}; follows by division a_m^r/(a_m−a_s) and the zero kernel row. Thus linear combinations of source sequences a_m^r, r=1..F, realize ANY polynomial of degree<F, the same polynomial simultaneously for every small color S. For each large L' choose v_{L',T} to realize arbitrary polynomial with coefficient column P_T[:,L'], giving matrix P_T of size F×g; likewise c_L^S realize Q_S[:,L] arbitrary polynomials, Q_S size F×g. Independent choices legal.

Let W polynomials monomials x^p, x^q, 0≤p,q<F evaluated at S,T roots. The Cauchy inverse interpolant of target x^q is G(x)=x^q(1−V_T(x)/V_S(x))=(u_T−u_S)x^q/(x^F−u_S), proper because q<F. In expansion G=Σ_s α_s/(a_s−x), residue α_s=−(u_T−u_S)a_s^{q−F+1}/F. Thus pairing Σ α_s a_s^p is u_S−u_T if p+q=F−1, and zero otherwise by root sum (exponent lies from −F+1 to F−1, only multiple F zero). The exact bilinear pairing matrix is (u_S−u_T) J, J the invertible anti-diagonal reversal. Consequently, absorbing global harmless sign and J into Q, the dominant residual is the exact DIFFERENCE MODEL

  M_ST = d_ST (P_T−P_S)^T Q_S, S≠T,
  M_SS=0,
  d_ST=(u_S−u_T)/(ν_S−ν_T) symmetric.

This is a square on r0 source and target blocks of dimension g; P_S,Q_S freely chosen F×g matrices. Coefficients u_S,ν_S pairwise distinct nonzero (ν need nonzero only convenient). Thus proving rank in this simpler model suffices for the actual full pole, including all g>F cases where it succeeds.

## 4. All g≤F (g≥2) by genuine pair/triple matrix blocks

Embed arbitrary g×g matrices in first g rows of P,Q. Partition the r0 small colors into disjoint pairs when even, or pairs plus one triple when odd≥3. If r0=1 this construction has zero D-model block, use earlier incomplete-cluster theorem for r0=1 (F≥2). For a pair choose P_A=0,P_B=I, Q_A=Q_B=I, so offdiagonal invertible. For a triple A,B,C choose P_A=0,P_B=I,P_C=M (M diagonal with distinct entries not0,1), Q_A=Q_B=I, Q_C=Q a cyclic permutation matrix with no fixed points (possible g≥2). Give ν distinct values in each package tending to same package mean with distinct slopes and different means between packages. Multiply M_ST by that package coalescence parameter; leading coefficients vanish between packages, within packages symmetric nonzero scalar factors. Pair rank remains full. In triple these symmetric coefficients can all be absorbed by scaling row/column groups (choose nonzero scalars x_A,x_B,x_C with x_A x_B d_AB=x_A x_C d_AC=x_B x_C d_BC=1, possible over C), so analyze unit factors. Equations on u_A,u_B,u_C:

 u_B+M^T u_C=0,
 −u_A+(M^T−I)u_C=0,
 −M^T Q u_A+(I−M^T)Q u_B=0.

Substitute first two into third to obtain (M^T Q−Q M^T)u_C=0. This commutator has nonzero entries at every cyclic permutation position (diagonal entries of M distinct), hence invertible. Thus each triple full rank. Factor g=1 uses the separate exact one-large proof. Choose finite package ν preserving full determinant, then η,δ,ε as §2. This proves every g≤F with any r0, including original large-remainder gap.

## 5. Recursive scalar-channel reduction for g>F

The same DIFFERENCE MODEL yields more cases. Write g=g_1+...+g_F with nonnegative integers g_a (empty channels allowed). Partition the g coordinate indices into channel groups of sizes g_a. Choose row a of every P_S and Q_S supported only on channel a. Then each block (P_T−P_S)^T Q_S is direct sum across a; the whole residual splits into independent scalar-channel problems:

 u_T∈C^{g_a} ↦ (Σ_{T≠S} d_ST (p_T−p_S) (q_S·u_T))_S,

where p_T∈C^{g_a} is transpose of that channel row of P_T and q_S row of Q_S. This is precisely the full ordinary Loewner pole map of dimension g_a with normalized target vectors (1,p_T) (quotient by (1,p_S) maps to p_T−p_S), source covectors q_S. Here target second coordinates need NOT equal u_T because the coefficient d comes independently from the small root/scalar parameter; therefore any earlier full pole witness with that additional physical identification suffices, and in fact more flexibility available. For each channel a nonzero rank witness is a nonempty polynomial open on common u,ν and independent channel parameters. Hence any finite collection of proven scalar-channel ranks may be imposed simultaneously with the SAME u_S,ν_S (no conflict of convenient witnesses). This reduces larger g to smaller g_a and shorter t'=r0 provided Σg_a=g and each scalar-channel rank proved. If not, no arbitrary rank inferred.

For example, if g=F(m−1), m≥2, and r0 is divisible by m, assign each channel g_a=m−1. For each channel partition the r0 small labels in packages of m; within each package take q_S to be a circuit any m−1 independent and p_T affinely independent. Use ν coalescence within package (u distinct), so leading output at S sees m−1 independent differences and every source sees m−1 independent q. This is exact direct edge contraction, square full. Cross-package terms suppressed. Hence arbitrary g>F in this explicit divisible family. More generally any channel sizes g_a with g_a+1|r0 work by same argument. Known smaller pole proofs may replace divisibility. This is a recursive finite sufficient condition, not a universal scalar-channel theorem.

## 6. Exact Gale and physical marks, adjacent complete-format corollary

Choose nonzero large-label weights in each large color with their sum a fixed common s and weighted a sum a fixed common t0 (same for all large groups), possible generically since F+1≥3, distinct a. At η=0, each small color can choose nonzero weights with the same two moments (F≥2, choose common s,t0 generic; if F=2 avoid its finite forbidden ratios). For finite small η the additional terms from large z perturb lie entirely in small ζ span; adjust each small color's two moments to s and t0 minus its respective large perturb contributions. Solve linearly near the previously chosen nonzero weights using any two independent label moment columns; weights remain nonzero. Then Σz=sΣζ=0 and Σa z=t0Σζ=0 exactly after subtracting perturb contributions. To avoid dependence on how small η was chosen for full residual, one can choose η sufficiently small for both open requirements; or choose generic large weights and solve directly as one-large proof. Scaling each z_j only rescales its own dual output, so invertibility unchanged. Distinct λ perturb and generic P rank/frame conditions likewise preserve determinant, Z spans from small directions plus independent large directions (their ζ_L components unchanged; total circuit spans). Construct Y normalized rows 1,a and B basis of actual annihilator frames, return to finite reverse-core physical scalar and A-motion parameters, arbitrary h-tail extension.

The adjacent complete-format e=0 corollary from the one-large note applies to every full pole established here: same h,t=h+k, choose tail count m≡−k−1 mod (h−1) to give adjacent residue3, grow ≥3 base factors, choose d≡r+h mod h(h−1) in sufficiently long true critical floor interval, then both critical ranks expected by divisible full groups. Arbitrary tensor order≥4 supported. No claim for all d or all partial widths in these large-residue families.
