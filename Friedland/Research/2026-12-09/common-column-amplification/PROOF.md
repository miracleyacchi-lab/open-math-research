# Shared-column block amplification for the exact rectangular H2 and H3
2026-12-09 JST. Mathematical proof (M), exact finite modular certificates (C), no Lean compilation or official submission (O).
Target: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean . H2: 5<=b<c<2(b-1), a=3. H3: 4<=a<=b<c<(a-1)(b-1). Both require r=ceil(abc/(a+b+c-2)) actual triples in grid [0,2abc], then surjectivity of the three-arm tangent matrix. This is the rectangular target, not the old equal-long-axis H2.
Sources: Friedland, LAA 436 (2012) 478–497, Theorem 3.4 and (5.3)–(5.9), https://arxiv.org/abs/0805.3777 ; Bruzda–Friedland–Zyczkowski, LMA 72 (2024) 1796–1859, section 4.4 https://doi.org/10.1080/03081087.2023.2211717 ; Abo–Ottaviani–Peterson, Lemma 2.2, https://arxiv.org/abs/math/0607191 . The cited surveys establish specific square formats (and other special families), not a general low-first-axis rectangle theorem. Do not rely on the overly broad wording of the formal problem description without a precise theorem.

## 1. General shared-column gluing
Let A=C^a, B=direct sum B_i of dimensions p_i, C=S direct sum (direct sum C_i), with dim S=d and dim C_i=q_i. Use n_i genuine labels in A x B_i x (C_i+S), extend by zero in the other blocks. Set r=sum n_i.
Sufficient conditions:
(D_i) the full three-arm matrix in A x B_i x (C_i+S) with n_i labels is onto;
(X_ij) for i!=j, the sum
 span{x_it tensor y_it} tensor C_j + B_i tensor span{x_ju tensor pr_Cj(z_ju)}
 in the order A,B_i,C_j is the entire A x B_i x C_j. The two collections of factors in X_ij may be freely chosen to establish one nonzero minor.
Proof: Let a trilinear form F annihilate all original arms. Own labels force its restriction to A x B_i x (C_i+S) to vanish by D_i. Cross block A x B_i x C_j is killed by the old C arms from i and the B arms from j; the shared S contribution from j vanishes already. Thus X_ij kills each remaining block. All these local conditions hold simultaneously: each successful minor is a nonzero polynomial on the SAME affine space of allowed factors (unused coordinates are unrestricted, and the projection onto each individual local factor space is surjective). A finite product of nonzero polynomials over C is nonzero. No independence of all local tests at the chosen common tuple is asserted or required. This is an actual common-factor proof.

## 2. Exact adjacent-strip theorem
For every a>=3,b>=3, c=b+a-2 and r=ceil(ab/2), the full three-arm matrix is onto for some actual factors. In the sorted critical range this proves all H2 cases c=b+1 and all H3 cases c=b+a-2.
First prove a=3 and arbitrary b, then general a. Partition B into planes (dimension 2) and, if b is odd, exactly one block of dimension 3. Take C_i of matching widths and shared S of dimension a-2; use a labels per plane and ceil(3a/2) labels in the triple. The count is exactly ceil(ab/2), which equals ceil(abc/(a+b+c-2)) since c=a+b-2. No two distinct triple blocks occur.
(D2): A x C^2 x C^a with a labels. Choose x_t=e_t,z_t=e_t, y_t=(1,t) with distinct t. For each first-coordinate slice i, the B arm at label i fills its C-coordinate i, while every other C-coordinate j is filled by y_i from the C arm and y_j from the A arm of label j. This works for all a>=3.
(X22): A x C^2 x C^2, a labels on each side. Left choose x_t=e_t, y_t=(1,t); left arms force conormal slice F_t=ell_t tensor f_t with ell_t annihilating y_t. Right choose x'_t=e_t+e_(t+1 cyclic), z'_t=(1,t) (distinct t). At each t, the right B arm forces f_t(z'_t)=f_(t+1)(z'_t)=0 because ell_t and ell_(t+1) independent. Thus f_t vanishes on two independent z' vectors, hence F=0. Uses actual common x factors for each set of arms.
For a=3, D3 is the finite (3,3,4,r=5) full matrix certificate (36 x 50, rank 36 modulo both 101 and 103). X32 is the finite (3,3,2;5,3) cross certificate (18 x 19, rank 18 modulo both 101 and 103), and X23 is its transpose after swapping the two label groups. Together with D2,X22 and gluing, this proves a=3 for all b>=3, including odd b, without extrapolating any numerical sequence.
For general a, D3 is the already proved (3,a,a+1) by permutation of A,B, since its number of labels is ceil(3a/2). X32 for arbitrary a: split A into 2-dimensional blocks and, for a odd, exactly one triple. Allocate (3,2) left/right labels to each plane, (5,3) to the triple, supported in that first-coordinate block. Each plane is the finite (2,3,2;3,2) certificate (12 x 12, rank 12 modulo 101,103); the triple is the previous (3,3,2;5,3) certificate. Sum counts ceil(3a/2),a; since the supported first-coordinate blocks are direct, all are spanned. Thus X32 and its transpose hold. Apply gluing. This proof is not circular: the a=3 case uses only three literal finite geometries, D2 and X22 before general a.
For a>=4,b>=a, c=b+a-2 is strict critical: (a-1)(b-1)-c=(a-2)(b-2)-1>0. For a=3,b>=5, c=b+1<2(b-1).
Projection preserves a full tangent witness when a factor coordinate is removed, and extra labels may be padded. Consequently for all a=4,b>=4, c=b+1 also has expected rank 2b: 4b(b+1)/(2b+3)=2b-2b/(2b+3), whose ceiling is 2b. More generally project to any smaller c still in the same expected-rank plateau; do not infer fullness when the expected rank drops.

## 3. Arbitrary repetitions of a rectangular seed
Let p,q,d,n positive integers, a>=3, n=apq/(p+q) integral, and let
 0 <= a*p*(q*(a-2)-d*p) < (p+q)^2.
Suppose the finite actual full tangent certificate for (a,p,q+d;n) is onto and the finite cross certificate for (a,p,q;n,n) is onto. For every integer g>=1 use g repeated identical dimension blocks with d shared columns. Section 1 proves full span at (a,gp,gq+d;gn). The exact expected rank is gn, because
 gn - a*(gp)*(gq+d)/(a+gp+gq+d-2)
 = a*g*p*(q*(a-2)-d*p) / ((p+q)*(g*(p+q)+d+a-2))
 lies in [0,1). Thus this is a theorem for ALL repetitions, not a finite-dimension trend.
Exact finite checks with the fixed integer factors from check.py over GF101:
 (a,p,q,d,n)=(3,10,15,1,18): diagonal 480/480, cross 450/450;
 (3,12,15,1,20): 576/576,540/540;
 (4,6,10,3,15): 312/312,240/240;
 (5,4,6,4,12): 200/200,120/120;
 (5,6,9,4,18): 390/390,270/270;
 (7,6,8,6,24): 588/588,336/336.
Use only repetitions satisfying the official inequalities. E.g. H2 (3,10g,15g+1) and (3,12g,15g+1) for g>=1. H3 (4,6g,10g+3) g>=1, (5,4g,6g+4) g>=2, (5,6g,9g+4) g>=1, (7,6g,8g+6) g>=2.

## 4. Official integer grid and audit
Any nonzero maximal minor of the actual full tangent matrix has total degree at most 2abc. A nonzero polynomial over C of degree at most D cannot vanish at every point of {0,...,D}^N (induct on variables using the univariate root bound). Thus the exact bounded grid with D=2abc suffices even if the intermediate finite field factors have larger entries. Surjectivity quantifies over all tensors AFTER factors fixed. Modular full rank implies a nonzero integral minor, hence complex full rank; no floating-point arguments.
Reproducer: check.py uses NumPy integer arrays, exact modular pivot elimination. Necessary small certificates were full at GF101 and GF103. Six repeated-seed checks passed over GF101. Direct original tangent matrix tests for 10 shared-column configurations used fixed deterministic wide factors, same integer tuple for GF1009 and GF1013: 10/10 full at 1009, 9/10 at 1013 (7,7,12 rank 587/588 at 1013). Initial small-factor controls at 101/103 showed rank drops, including 3,6,7 rank119/126, 5,5,8 rank199/200, 6,6,10 rank346/360; these are failures of individual tuples, not generic upper bounds. All are retained in the audit summary. No finite scan is used for unbounded induction.
Remaining H2 general gaps c-b>=2 outside covered subfamilies and previously established results; remaining H3 arbitrary widths outside the stripe, projection plateaus, rays and earlier results. No claim all these examples are new relative to all archives or literature. No full H2/H3 proof, no Lean verification, no official writes. Existing old R2.H3 auxiliary counterexample is distinct from this H3.