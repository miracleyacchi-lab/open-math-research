# Exact marked defect upper for (3,3,5;4;1,2,0), and aligned-frame skew conormal test

2027-01-01 JST. Genuine generic marked upper via actual skew conormal, not inference from absent numerical full witness. Provides exact upper for a currently live recursive marked node; combine with independently true lower44 to obtain exact corank1. General sufficient upper for aligned-frame two equal factors, no new original AOP claim.

## 1. General actual skew conormal test

Format (N,N,C), N>=2. t generic ordinary full tangent labels, u A-direction, v B-direction, w C-direction auxiliary fibers (actual physical marks). If t<=N+1, the two ordered generic sets of t projective factor lines in A and B can be made identical after independent GL changes: t<=N extend independent vectors to bases; t=N+1 generic projective frame, map first N to basis lines and last to sum of basis vectors by independent diagonal rescaling in each factor. Nonzero representative scalars do not change affine tangent or auxiliary subspaces. Thus identify A and B so each ordinary label has aligned factor vectors x_i=y_i up to scalars. C factors arbitrary unchanged.
Consider only conormal H∈Λ²(A^*)⊗C^* (skew-symmetric N×N matrix valued in C^*), natural subspace of actual dual ambient, dim C N(N−1)/2. For any z∈C the matrix H(z) skew. At ordinary label (x_i,x_i,z_i), full ordinary tangent condition:
- C-direction arm x_i^T H(z) x_i=0 for all z automatic by skew;
- A/B-direction arms require H(z_i)x_i=0 / x_i^T H(z_i)=0, identical by skew. Contraction of skew matrix with fixed nonzero x_i has image in x_i^perp dim N−1, so at most N−1 independent conditions (not raw full N). 
A-direction auxiliary fiber fixes actual B factor y and C factor z, requires H(z)y=0; at most N−1 constraints. B-direction auxiliary symmetric x contraction, same. C-direction auxiliary fixes x,y, imposes scalar bilinear contraction for all C basis vectors, at most C constraints. All counts true linear conditions inside one actual skew conormal space; no hypothesis of independence needed for lower conormal dimension. Thus
  corank >= max(0, C*N*(N−1)/2 − (N−1)*(t+u+v) − C*w).
Rank <= N²C minus this corank (also standard raw upper); generic aligned-frame chart nonempty open, so true generic upper (not lower from special x configuration). This argument applies only t<=N+1; more ordinary lines cannot generally be aligned. Other marked direction counts arbitrary.

## 2. Fixed marked node and exact defect

Take N=3,C=5,t=4,u=1,v=2,w=0. Raw expected 4*(3+3+5−2)+1*3+2*3=45 ambient. Skew conormal dim before conditions 3*5=15; ordinary and A/B aux total7 conditions groups of at most2 ⇒ corank>=1, true rank<=44. 
More explicitly four ordinary C z_i plus A-aux z0 independent generic projective vectors (5 total) can be C basis. Each ordinary slice skew matrix must kill its aligned nonzero ordinary x_i, leaving exactly1D in 3×3 skew space; A-aux slice must kill its actual fixed B y0, leaves1D. Thus 5D actual conormal satisfying ordinary/A-aux. Two actual B-aux constraints on their possibly generic combined C slices each cut at most2, still >=1D. No assumption auxiliary z independent of own z is needed for bound. 
Certificate delegate independently found true structural lower rank44 by actual C-axis split into widths2+3 with ordinary pops1+3, B-aux2 to width2, A-aux1 to width3. Actual child formats (2,3,3;s1;aux3,0,2) rank18 and (3,3,3;s3;aux0,1,1) rank26 on exact local charts, same supported physical core generic opens; sum44. On audit/preservation of that exact actual rank DAG, combine with upper -> exact true marked corank1. This note alone proves upper44, does not substitute for lower proof. 
No claim original ordinary problem defect beyond known literature; exact marked recursive defect is genuine and should not be promoted to raw expected45 in any dispatcher. General aligned-frame bound can reject other marked profiles when strictly below raw expected. No numerical sweep, no H3/Lean. Independent audit requested.

