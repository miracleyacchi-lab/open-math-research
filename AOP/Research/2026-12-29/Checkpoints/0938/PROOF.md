# Actual ternary square-core one-extra ordinary rank by coupled two-axis perturbation

2027-01-01 JST. New physical local theorem in (3,B,B), t=B+1 ordinary tangents (both core owner counts exceed B by ONE), arbitrary A-direction radial auxiliary counts. Coupled true perturbation gives four first-order and one second-order implied scalar constraints; no blanket generic maximal rank for both middle owner counts. Four bounded residue kernels, not format sweep.

## 1. Statement

For every B>=5, vector format (3,B,B), t=B+1 ordinary full affine tangents and u additional actual first-axis (A-direction) radial pure-core fibers, generic rank exactly
   min(3 B², (B+1)(2B+1)+3u).
In particular covers the one-extra ternary own population on equal core dims relevant in largest-axis partition of (B,B,B+1) upper. Does not apply B=3,4 (known exceptional ordinary formats) or t>B+1 or other aux types.

## 2. Actual special ordinary graph and perturbation

Take distinct ordinary labels a,b,c,d, and E of t−4=B−3 other labels. Since B>=5, choose distinct e,k in E. Use a single doubled B row R with ordinary y_a=y_b=e_R; all other rows singleton owned by c,d and E. Use a single doubled C column S with z_c=z_d=f_S; all other columns singleton owned by a,b and E. No pair shares both duplicated row+col. All x_l first-axis vectors in dimension3, every three distinct independent on generic open.
Perturb actual y_b=e_R+ε e_e and actual z_d=f_S+ε f_k, same nonzero ε; other factors fixed. Literal conormal equations x_l^T H(z)y_l=0 all z (C-arm), x_l^T H(z_l)=0 (B-arm), H(z_l)y_l=0 (A-arm).
For ε!=0, derive four exact additional scalar constraints:
- a A-arm H(z_a)e_R=0 and b C-arm imply x_b^T H(z_a)e_e=0;
- b A-arm H(z_b)(e_R+ε e_e)=0 and a C-arm imply x_a^T H(z_b)e_e=0;
- c A-arm H(f_S)y_c=0 and d B-arm imply x_d^T H(f_k)y_c=0;
- d A-arm H(f_S+ε f_k)y_d=0 and c B-arm imply x_c^T H(f_k)y_d=0.
These are actual consequences only divide by nonzero ε; each coordinate test involves literal same physical labels. No hypothetical independent rows.

## 3. Fifth exact coupled constraint (divide ε²)

Write g_{ij}=x_i×x_j in A^* (nonzero, span common annihilator of x_i,x_j). For actual conormal H and any ε, set
  U=H(f_S)e_R, V1=H(f_S)e_e, V2=H(f_k)e_R, W=H(f_k)e_e.
Because a ordinary C-arm and c ordinary B-arm, U∈span g_ac. Because c B-arm and singleton e C-arm, V1∈span g_ce. Because a C-arm and singleton k B-arm, V2∈span g_ak. Because e C-arm and k B-arm, W∈span g_ek (e,k distinct, all these actual singleton owner labels unchanged). 
Literal perturbed arms yield
  x_d·V1=−ε x_d·W  (d B-arm at row e),
  x_b·V2=−ε x_b·W  (b C-arm at col k),
  x_b·U=−ε x_b·V1  (b C-arm at col S),
  x_d·U=−ε x_d·V2  (d B-arm at row R).
All denominators below nonzero by every-three-independent x. Thus
  x_b·U=ε² (x_d·W)(x_b·g_ce)/(x_d·g_ce),
  x_d·U=ε² (x_b·W)(x_d·g_ak)/(x_b·g_ak).
Since U∈span g_ac these satisfy (x_d·g_ac)(x_b·U)=(x_b·g_ac)(x_d·U).
For ε!=0 write W=ω g_ek, eliminate U and clear denominators & ε²:
 ω * [ (x_d·g_ac)(x_d·g_ek)(x_b·g_ce)(x_b·g_ak)
       − (x_b·g_ac)(x_b·g_ek)(x_d·g_ak)(x_d·g_ce) ]=0.
The bracket is a NONZERO polynomial in actual x coordinates: take x_a=(1,0,0), x_b=(0,1,0), x_c=(0,0,1), x_d=(1,1,1), x_e=(1,2,3), x_k=(3,1,2); two products 6 and −7, difference13 (denominators x_d·g_ce=−1, x_b·g_ak=−2). This witness need not itself every-three independent; nonzero polynomial open intersects generic triple independence. Thus for generic actual x, for all ε!=0, W=H(f_k)e_e=0 EXACT as consequence. 
Append these five derived constraints (last full vector zero, others scalar) to original actual system for ε!=0, rank unchanged. Keep fixed generic x satisfying polynomial nonzero. Specialize augmented matrix to ε=0: every nonzero rank minor there persists for generic ε≠0 by polynomial continuity. No illegal rank assumption about original ε=0 duplications, no need differentiability of kernel basis. Additional radial aux constraints fixed actual pure pairs included.

## 4. Exact augmented ε=0 conormal

At ε=0, ordinary row owner sets and col owner sets. Doubled row conormal line annihilates x_a,x_b; any singleton column different owner kills by third independent x, or owner a/b same kills by own full radial; doubled col similar. At doubled row×doubled col four labels kill. Thus ONLY singleton rows (owners E plus c,d)×singleton cols (owners E plus a,b) have variables, scalar line g_{ij} for distinct owners; shared E diagonals zero by ordinary full A-arm. No free rows/cols because all B rows and cols occupied. 
The four derived scalar kills eliminate literal cells (e,a),(e,b),(c,k),(d,k), since their scalar line evaluated by third distinct x nonzero. Fifth derived W=0 kills cell (e,k) (different E owners). These five distinct scalar cells; no other dependencies, all allowed cell variables independent actual augmented constraints. Dimension
 (B−1)^2−(B−3)−5=B²−3B−1=3B²−(B+1)(2B+1),
raw expected. Need actual pure radial packing for this fixed shape of scalar cells, then transfer by §3.

## 5. Symbolic head tiling and four bounded residual cell kernels

Let E size p=B−3>=2. Choose E_small containing designated e,k, size p0=2 if p=2, or p0=3+(p mod3)∈{3,4,5} if p>=3; E_large=E\E_small multiple3. Ordinary E_large×E_large offdiag head packed by CP0845 Gardner transitive triple rank3 marks. Large rows vs small cols (E_small plus a,b) and small rows (E_small plus c,d) vs large cols are disjoint-label rectangles, one side multiple3, both >=2; tile by actual 2×3/3×2/3×3 kernels from earlier marked ternary rectangle source. None of five extra zeros outside small head. Every completed head block rank3, its cell variables fully zero; no leftover. 
Remaining small grid size (p0+2)×(p0+2) with row labels E_small,c,d, col labels E_small,a,b, shared E_small diagonals zero and exactly five extra zero cells as above. Fix e=0,k=1 in E_small. Every other cell scalar cross of actual row/col owner vectors. Four small models p0=2,3,4,5, dims D=(p0+2)^2−p0−5 =9,17,27,39. Stored actual integer owner x and radial y,z coefficients, exact GF1009 rank witnesses full D and first 3 floor(D/3) rows independent, so actual ordered pure mark sequence rank3 except permitted last1/2. Independent verifier reconstructs all scalar line directions, excludes precisely the five cells, checks actual rank. 
Whole physical aux list = completed large blocks then small residual, all support actual B,C coordinate sums. Rank minors for each block nonzero polynomials in same actual x owner parameters (local seed proves nonempty opens), intersect generic triple independence and nonzero fifth coefficient open. No conflicting fixed x values. All completed variables independent zero, no small head cross support outside residual. Thus one actual pure mark sequence reaches conormal saturation with prefix ranks3 except final. For any u choose prefix or append after full. Nonzero minor in augmented ε=0 system yields genuine actual generic nonzero ε rank, universal raw/ambient upper reaches equality. 
Sources CP0845 ordinary directed packing SHA b3ab22cd3c7251bf831558f5bf0fac63adc820f8429d7895c44fbd5003fefca4, disjoint rectangle exact seeds SHA208074350f86ae85d347b231e1c67c852e52454090d9fb199866297e2f3a27b8; preceding one-axis middle perturbation separate SHA5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7. Current coupled perturbation and fifth exact relation new. No H3/Lean, full AOP claim, or shape scan. Independent math and fixed kernel audit requested.

