# Arbitrary-first-axis upper critical floors by signed charged supports

30 December 2026 JST. Characteristic-zero mathematical proof, secondary audit requested, no Lean and no finite seeds. For integer a≥7, b≥24a, put L=a+b−2, r=floor(abc/(L+c)), E=ab−r, d=E−b, f=E−L, and n=a−2. Suppose the strict balanced format b<c<(a−1)(b−1) satisfies f≥2 and 2d≤b+n−2. Then the true r-point affine tangent rank is r(L+c). The larger or smaller critical rank must not be substituted for this literal r. The separate V24 ceiling at the format, or another valid ceiling proof, gives all ranks; no condition on the official Lean side is changed.

## 1. Genuine signed charged criterion

Let σ=rL−cE≤0. If actual floor independence fails, the genuine generic tangent corank ν satisfies ν+σ≥1. In this domain E/b≤3/2+1/48, since b≥24a. The exact floor E=ceil(abL/(L+c)) implies γ=c/L≥a/(E/b)−1>3.60, so c>E,L and α=1−L/c>.72. Also r>E, r−1≤(a−1)(b−1), and r−1≥c: use abc/(L+c)−c=c(ab−L−c)/(L+c)≥2c/(L+c)>1 because strict balance gives c≤ab−L−2 and c>L. These are the contact hypotheses actually needed, not any ceiling-only rounding.

Use the exact signed argument in AOP-Five-Axis-Signed-Charged-Schubert-High-Floor-20261230.md §1, but with k genuine full dominant marked pair tangent normals. The original geometry is [CHARGED_SCHUBERT §1](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/half-anchor-width-free/CHARGED_SCHUBERT.md), blob 41bb82d1f6aee65b7ec7dcd90ec3c99fe2637c8c. For 0<w<L, the terms ν+σw/L≥ν+σ≥1 give both true strict movement and the charged Schubert term max(0,1+cQw−cp), with Q=E/L. The rest of its genuine support proof is unchanged. Explicitly the first FOLDED_CROSSES contact inequality retains −ν−σ, and the second is (c−w)s ≥ (Q−1)(c−L)w+(r−w)j+ν+σw/L; the fixed-pair lift retains exact differential rank ν+rw−cp. Because γ>Q, the scalar convexity calculation of CHARGED_SCHUBERT §1 yields, at a true defect:
  k < max(Q+1/(αu), Q²/u), with u=f/L and Q=1+u.                         (1)
No dominance claim for all labels or generic replacement of shared pair-product cross cells is used. Only the selected k true full planes need dominate for this criterion.

## 2. Moderate d≤b/3: all compatible costs equal zero

In [TWO_FREE_OFFSETS §1](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/small-axis-and-width-free-reductions/TWO_FREE_OFFSETS.md), blob 5e9bbf2a5f5d6b1b8908ecf41bcf6b556f217201, take n genuine batches each of size
  T=min(floor((b−d)/d), floor((b−2d)/n)), k=nT, b_0=b−k.
Its theorem §1 is for n batches, with n=a−2 giving the n principal rows, the common inclusion and the companion. The numerical application for a=5,6 in its §2 is not what we invoke. Here T≥2, b_0≥2d and b_0≥d+Tf, so its actual conditions t_g f≤b_0, 2r_g≤t_g f, and Σ_(g≠h)r_g≤2d hold with r_g=(d+Tf−b_0)_+=0. Thus we have a genuine dominant k-tuple before any arithmetic charge is applied.

For the inequalities let e=n/b≤1/24 and x=d/b. The two floor estimates give
  ku ≥ min{[n f/d](1−2x)/(1+e), f(1−2x−e)/(1+e)}.                      (2)
Also u≤x and γ≥7/(1+x)−1. Compare ku with max(Qu+1/α,Q²), the normalized right side of (1).

* If f=2, x=a/b≤1/24, n f/d≥10/7, u≤1/84, and α≥118/143. Formula (2) gives ku≥44/35, whereas both normalized terms are <1.225.
* If 3≤f≤n, then x≤1/12, u≤1/24, α≥58/71 and n f/d≥15/8. Formula (2) gives ku≥3/2, whereas the normalized terms are <1.268.
* If f>n and x≤1/10, then n f/d≥5/2 and f≥6. Formula (2) gives ku≥48/25. Here α≥48/59, and both normalized terms are <1.34.
* If 1/10<x≤1/5, each of the two integer bounds making T gives T≥3b/(5d). For the first use floor(b/d)−1≥b/d−2 and b/d≥5; for the second use (b−2d)/n−1≥67/5>6>3b/(5d). Also f/d=1−e/x≥7/12. Thus ku≥42/25. Here α≥23/29, and both normalized terms are <1.501.
* If 1/5<x≤1/3, then T≥b/(2d): for the first bound use floor(z)−1≥z/2 for z=b/d≥3 (on [3,4) it is 2, above 4 use z−2); for the second use (b−2d)/n−1≥7>5/2≥b/(2d). Also f/d≥19/24, hence ku≥19/10. We have α≥13/17, so the terms are at most 16/9.

These five cases include all f≥2, d≤b/3. Every comparison is strict and uses only displayed rational bounds. A true defect would contradict (1).

## 3. Seam d>b/3 and 2d≤b+n−2: arbitrary numbers of singleton batches

Use the actual geometric argument of [MOVABLE_COMPANION §1](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/half-anchor-width-free/MOVABLE_COMPANION.md), blob 37a4533b06fe81a9ecef9014cdd27cabff1f4789. Its paper statement restricts a≤10 to the later numerical exclusion; the following verified §1 specialization gives the geometric realization for arbitrary n≥5 without using that conclusion. Use exactly two size-two principal batches and n−2 singleton principal batches, so k=n+2=a, b_0=b−n−2. The given bound is precisely b_0≥2f, and f> b/3−n≥7n since b≥24a, hence b_0≥d. The balanced pencil orbit therefore exists, all t_g f≤b_0, and each restricted own f-plane is injective on Y_0 as in TWO_FREE_OFFSETS. For an opposing batch, the exact comparison count from the **open first arm** (use the f-plane itself, not its whole d-plane) is R_g=((t_g+1)f−b_0)_+. Singletons contribute zero; each size-two contributes at most f, and every opposing stack has at most 2f rows. Its weighted incidence requires 2R_g≤t_g f, true. For the actual movable companion varying over one irreducible common chart, the rank of the f own equations stacked with the surjection P is at least min(b_0,d+f), so the available core component V_j has dimension min(d,b_0−f)≥f. Together with the freely varying z_D, the exact opposing compatibility map on V_j⊕D has room at least 2f. Freely varying opposing lifts therefore realize all right sides, as in the original one-label rank proof; the infinitely many possible values of a do not affect that finite intersection of opens for each format. The span of the two special rows and n principal rows is exactly a-dimensional. The final open first-arm basis consists of the companion plus n−1 opposing principal evaluations, i.e. n=a−2 independent evaluations, precisely d−f=n. The reconstruction radials and scalar marked products are unchanged. There is no use of n≤8 in the geometric proof, and all needed inequalities have been verified above.

Now u>(1/3−1/24)/(1+1/24)=7/25 and u<1/2. With α>.72, one has
  Q+1/(αu)< 3/2+1/[(18/25)(7/25)]<6.47,
  Q²/u=u+2+1/u<5/2+25/7<6.08.
Both are below k=a≥7, contradicting (1). This completes the theorem.

For f=1 a different actual construction, AOP-Arbitrary-MinAxis-Physical-High-End-f1-20261230.md, needs only b≥5(a−1), and supplies the one missing offset if its independent audit passes. Neither theorem asserts anything for 2d>b+n−2. In the present strict balanced setting f≥1 follows already from c≤ab−L−2 and c>L, so there is no hidden f≤0 case here.
