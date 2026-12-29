# Six-row signed high-band critical floors already for b>=150

30 December 2026 JST. Paper-level extension of the pinned true CHARGED_SCHUBERT and SMALL_SEAM contact geometries; independent audit requested. No Lean or full min6 assertion. Let a=6, b>=150, b<c<5(b−1), L=b+4, r=floor(6bc/(L+c)), E=6b−r, f=E−L, d=E−b=f+4. If E<=2b, the true floor attains r(L+c), and the pinned all-six-row ceiling supplies all other ranks on this region.

## Genuine signed contact, middle part 3b/2 < E <= 2b

Here c>=2L (exact from E=ceil(6bL/(L+c))), c>E, r>E, r−1>=c (since c<=5b−6 and 6bc/(L+c)−c>=2c/(L+c)>=4/3), r−1<=5(b−1). The second-width SMALL_SEAM actual shared scalar quotient at a=6,d>=24 is valid since d>b/2>=75, b>=31; it uses the pinned actual fixed scalar quotient (not a generic replacement of intersecting two-owner K_i). Use the signed exact matter already proved for a=5 in AOP-Five-Axis-Signed-Contact-Mid-High-Floor-20261230.md, unchanged in its rank identities for a=6: under true defect, nullity ν satisfies ν+σ>=1 with σ=r(L+c)−6bc<=0. Thus in the exact support/movement relations ν+σw/L>=1 for 1<=w<L. This preserves both strict movement y>u(γ−1)/(γ−x) and true normalized Schubert charge max(0,1+cQ w−c p_Z), with x=w/L,y=g/w,u=f/L,Q=1+u,γ=c/L. The contact and common scalar domain are actual through the archived incidence and fixed-pair lifts, so no sign reversal in those geometric steps is assumed. We do not need the nodal score at all in this six-row branch.

Exactly as in original SMALL_SEAM §2, if y>=u the uncharged bound with strictness at equality gives a<Q²/u. Otherwise charge-positive gives a<B(x,y) with
 B=(1+y)^2/y+(u−y)(1+y−γ)/[(1−x)y].
Since γ>=2 and y<u<1, replace x by zero to increase this expression. Then B(0,y)=Q+γ+(Q−γu)/y, whose maximum over uα<=y<=u is max{Q+1/(αu),Q²/u}, where α=1−1/γ>=1/2. With u>(b/2−4)/(b+4)>=71/154 and u<1, each scalar bound is decreasing in u at α=1/2 and both are <6 at u=71/154. This contradiction proves the true floor in this whole middle interval. No nodal-degree assumption has been imposed on the tangent witnesses.

## True signed charged bound for E<=3b/2

If f=1 or 2, the genuine arbitrary-d physical perturbation theorem AOP-2-Three-Factor-Arbitrary-d-Physical-Perturbation.md applies with p=4 and that theorem's d=f. Its sufficient floor(b/(4+f))>=max(3,11f−2) holds for b>=45 and b>=120 respectively. In strict balanced c<5(b−1) the exact E>L as before, so f>=1. It remains f>=3.

The signed CHARGED_SCHUBERT argument of AOP-Five-Axis-Signed-Charged-Schubert-High-Floor-20261230.md §1 is independent of a except for the selection of true jointly dominant k marked normals. It gives a defect only if k<max{Q+1/(αu),Q²/u}; here c>E, c>L hold since E<=3b/2 implies γ>=3. The true floor implies lower
 α>=α_0=(4b−2d)/(5b−d), 
using γ>=6b/E−1. We now verify genuine dominance and the two scalar contradictions.

If b<5f, then f>=31 and 2d<=b. For 2d<=b<2d+6 use actual MOVABLE_COMPANION §1, k=6; for 2d+6<=b<3d use exact CHARGED_SCHUBERT §3, k=7 when b>=2d+7 and 3(d+2f−b+7)<=2d, otherwise k=6. These conditions are in the archived source for a=6,n=4 and f>=10. The k=6 alternatives imply b<=(7f+25)/3 (because 2f+15<=(7f+25)/3 for f>=31); k=7 implies b<3f+12. For 3d<=b<5f, use the exact TWO_FREE_OFFSETS §1 four batches (3,3,2,2), k=10, b_0=b−10>=3f+2>=2d. Their true compatibility losses are <=d−2 for size 3 and <=2 for size 2, hence each opposite triple costs <=2(d−2)+2<2d and 2r_i<=t_i f; also t_i f<=b_0. This avoids relying on a larger-b ceiling-only synthesis.

For fixed f and b>=2d, both F_0=1+u+1/(α_0u) and G=Q²/u increase with b. For F_0 the derivative of the reciprocal term is
 (20b²−20bd−24d+2d²)/(f(4b−2d)^2) >= 1/f:
the difference of the numerator from (4b−2d)^2 is 4b²−4bd−2d²−24d>=6d²−24d>=0. The u derivative is strictly larger than −1/f. For G simply use u decreases and u<1. At the three width maxima b=(7f+25)/3,3f+12,5f, u increases and α_0 is nondecreasing with f (for b=p f+q the derivative in 1/f has sign q−4p). Hence substitute f=31. The respective exact upper pairs are <(5.348,5.098),(6.207,5.801),(8.096,7.325). Each pair is less than k=6,7,10 respectively, ruling out defect.

If b>=5f, use genuine four equal batches in TWO_FREE_OFFSETS §1, of size
 T=floor[(b−ceil(d/3))/(f+4)], k=4T, b_0=b−4T.
Then b_0>=Tf+ceil(d/3), and each compatibility loss s_i=max(0,d+Tf−b_0)<=floor(2d/3). The other three sum to at most 2d. Also b_0>=2d: for f>=8 use b_0>=b f/(f+4)>=5f²/(f+4)>=2(f+4), and for f<=7 use b_0>=3b/7>=450/7>2(f+4). For f>=8 and b>=max(150,5f), T>=3 (use b>=5f directly for f>=9 and b>=150 at f=8), hence 2s_i<=Tf; for f<=7, T>=13, also enough. This verifies exactly the actual four-batch realization hypotheses, not just a scalar test.

Multiply the two charged right-hand terms by u, giving maximum of Qu+1/α_0 and Q². If 3<=f<=7, then u<=7/154 and α_0>=578/739; both upper terms are below 1.33. But
 ku >= [4f/(f+4)] [(b−ceil(d/3)−d)/(b+4)] >=(12/7)(135/154)>1.50.
If f>=8, use b+4<(T+1)(f+4)+ceil(d/3)+4 and T>=3:
 ku > 12 f/[4(f+4)+ceil(d/3)+4] >= 12 f/[(13/3)f+22] >= 1.694...
while u<=1/5 and α_0>=34/47 since d/b<=(f+4)/(5f)<=.3. Thus both upper terms are at most max(.24+47/34,1.44)<1.623. The exact rational inequalities are strict. These contradictions prove the signed high critical floor for b>=150. The proof does not cover E>2b, even by one unit.
