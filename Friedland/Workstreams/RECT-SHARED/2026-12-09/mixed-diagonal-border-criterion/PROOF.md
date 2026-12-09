# Exact mixed (1,1) border criterion for rectangular tensors
2026-12-09 JST. RECT-H2 and RECT-H3, original definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e. Mathematical proof plus exact modular checks; no Lean compilation or official acceptance.

Let 3<=a<=b<=c and 1<=k<=a. Pad r old triples in A x B x C with zero new B and C coordinates. Add k arbitrary new triples in A x (B+Cf) x (C+Cg). Consider projection of all three original tangent arms onto the border outside A x B x C. Write m=a-k and d=k-1. Then the border can be spanned if and only if

    r >= Rmin=max(m*(b-d),m*(c-d),ceil(m*(b+c-d)/2)).

Conditional only on Spans(a,b,c,r), this is also the exact criterion for existence of a full supported extension with r+k labels. The new labels may have arbitrary mixed old/new coordinates. The old labels are required to be zero-padded.

## Necessity
If some tuple succeeds, the nonempty Zariski-open full-rank set intersects the open where the k new first factors are independent and the new second/third factors have nonzero new coordinates. Normalize new points to (e_i,f+u_i,g+v_i) with u_1=v_1=0 by rescaling and changing f,g by old vectors, preserving the old interior. On the dual border write A_h(z)=F(e_h,f,z), B_h(y)=F(e_h,y,g), W_h=F(e_h,f,g), with F zero on the old interior. New second and third arms kill A_i,B_i for i<=k; the first new point's first arm kills all W_h. The other new first arms impose exactly A_h(v_i)+B_h(u_i)=0 for i=2..k and h>k. There remain m rows, each with b+c unknowns and at most d links. The old arms impose exactly A(x,z)=0 and B(x,y)=0, at most 2r scalar conditions. Hence 2r>=m*(b+c-d). Restricting to B=0 leaves at least m*(c-d) dimensions with only r conditions; symmetrically r>=m*(b-d). The normalization argument makes these necessary even for arbitrary mixed new factors.

## Sufficiency
Use normalized new factors and choose the d link rows (v_i,u_i) to form a d x (c+b) Vandermonde matrix with distinct nodes; every set of <=d columns is independent. For d=0 use the empty matrix.
* If c-b>=d, put n=c-d>=b. In each remaining row take n old points with x=e_h, z spanning n coordinate directions, y spanning B (repeat if needed). B_h vanishes; A_h has d coordinates left, killed by the links. Cost mn=Rmin.
* If c-b<d, put n=floor((b+c-d)/2), so 1<=n<b. Give each remaining row n old points with x=e_h and y,z the first n respective coordinate vectors. The surviving c-n and b-n coordinates total d when b+c-d is even, and d+1 otherwise. Even: links kill everything, cost mn=Rmin. Odd: one line remains per row and every coordinate on that support is nonzero, by full spark. Pair rows. In the second row exchange one retained A coordinate with one excluded coordinate by selecting the complementary old z coordinate constraints. The first and second A vectors are then independent, and both B vectors are nonzero. Add ONE old point x=e_h+e_j, z selecting a retained A coordinate exclusive to the first row, y selecting a retained B coordinate of the second row. The first scalar is killed by the A condition; then the second by the B condition. A singleton gets one ordinary extra point. Cost mn+ceil(m/2)=Rmin.
For m=0 nothing remains; extra old points can be padded.

If the old interior has an r-label full witness, its determinant and the border determinant are nonzero polynomials on the SAME old supported/new unrestricted parameter space. Their product is nonzero. At a common tuple, solve the border first and then correct the interior using old arms with only old coordinate variations, which have zero border. The exact bound is thus both necessary and sufficient conditional on an old witness. A full minor of the actual tangent matrix has degree at most 2a(b+1)(c+1). Repeated univariate root bounds give a full tuple in the exact integer grid of size 2a(b+1)(c+1)+1, fixing factors before forall T.

## H2 applications
Let R_a(b,c)=ceil(abc/(a+b+c-2)), s=c-b>0, delta=a-2. For a=3 in the official range, the unrounded value is
 f=3/4*(2b+s-1)+3/4*(1-s^2)/(2b+s+1).
Its increase in one diagonal step is 3/2*(1+(s^2-1)/((2b+s+1)*(2b+s+3))), in [1.5,2) since s<b. The expected increase k is 1 or 2; two consecutive 1's are impossible. Also c<=r<=2b by cross multiplication. For k=2 the threshold is c-1, so growth is always possible from an old full witness; for k=1 it is 2c>r, so no supported extension works. This classifies every H2 diagonal step, without proving the low-increment formats.

For each fixed s, the general expansion is
 f_a=(a/4)*(2b+s-delta)+a*(delta^2-s^2)/(4*(2b+s+delta)).
Eventually the correction has absolute value <1/4 and fixed sign; the ceiling increases by a upon increasing b by two for odd a. Thus the high-increment parity for H2 is eventually stable: only the low-increment target parity needs independent proof in the tail, and the other follows by the border theorem.

## H3 applications
For odd a=2h+1 and fixed s, eventually increases alternate h and h+1, since the half-integer ceiling pattern stabilizes. On high steps k=h+1 the threshold is <=h*c, and R_a=(a/2)*b+O(1)>h*c for fixed a,s and large b. On low steps k=h, the threshold >=(h+1)*(c-h+1)>R_a eventually. An explicit sufficient tail bound is b>=a*(abs(delta^2-s^2)+delta+s+2)+s+a+5, which makes the correction <1/4 and both inequalities true. Hence each fixed odd a,s has a reduction to one parity, not a full proof. For fixed even a=2h>=6 and s, eventually k=h and 2r<h*(2b+s-delta)+2.5 whereas 2Rmin>=h*(2b+s-h+1); difference h*(h-1)-2.5>0. Thus all sufficiently large such diagonal steps fail in this architecture, even with mixed new labels. For a=4,k=2, threshold 2(c-1): s=1 gives r=2b and succeeds, while s>=2 gives 2(c-1)-f_4=2*((c+1)*s-2)/(b+c+2)>1 and fails. The old 4x4x5 GF2 seed independently replays rank80, so the a4 gap1 theorem also follows anew.

These are obstructions to old-support-zero diagonal growth, not to the conjecture or to methods moving old supports. Neither H2 nor H3 is closed. No literature-priority claim, no use of false auxiliary R2.H3, no reliance on unmerged PRs. Pinned prior related proofs: supported-one-column blob ed99313e86bcbe00dfca390839f183da4628f78c; common-column amplification blob 036914969fb0474a177677ea0e8eefcc4d179622; shared-corner proof blob 8d85b1553625d8de5fbba3e3cbd4816963812866. References: https://arxiv.org/abs/0805.3777 and https://arxiv.org/abs/math/0607191.
