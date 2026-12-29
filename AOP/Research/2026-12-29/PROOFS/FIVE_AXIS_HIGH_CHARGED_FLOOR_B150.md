# Signed high charged five-axis floors already for b>=150

30 December 2026 JST. Exact strengthening of AOP-Five-Axis-Signed-Charged-Schubert-High-Floor-20261230.md. Reuse its actual contact/Schubert theorem with signed deficit, and its original geometric strata, but sharpen its final scalar contradiction. No tangent enumeration or Lean. Throughout a=5, b>=150, b<c<4(b−1), E=5b−r at the true floor, E<=3b/2, f=E−(b+3)>=3, d=f+3, u=f/(b+3), Q=1+u. A genuine defect would force k<max(F,G), where
 F=Q+1/(αu), G=Q²/u, α=1−1/γ, γ=c/(b+3).
The exact true floor implies E>=5b/(1+γ), hence
 α >= α_0=(3b−2d)/(4b−d).
This sharper bound uses the actual relationship between f,b and c; it does not replace true geometric marks.

## Region b<4f

Here f>=38 and b>=2d. The original actual joint dominance choices (k=6,7,9) remain valid: for 2d<=b<2d+6 use MOVABLE_COMPANION k=6 (f>=10); for 2d+6<=b<3d use CHARGED k=7 when b>=2d+7 and 2b>=5f+14 or k=6 otherwise; for 3d<=b<4f use exactly the three b_0=b−9>=3f anchored batches of 3 in TWO_FREE_OFFSETS (the original scalar extensions require only f>=6). Every k=6 case satisfies b<=(5/2)f+7, since also 2f+12<=(5/2)f+7. Every k=7 case has b<3f+9; k=9 has b<4f.

For fixed f and b>=2d, both (F_0=1+u+1/(α_0u)) and G increase with b. For G, use G=2+u+1/u and 0<u<1/2. For F_0, the derivative of 1/(α_0u) is
 (12b²−16bd−15d+2d²)/(f(3b−2d)²),
which is at least 1/f because the numerator minus (3b−2d)² is (3b²−4bd−2d²−15d>=2d²−15d>=0) for b>=2d and d>=41. The derivative from u is −f/(b+3)²>−1/f. Therefore substituting the three upper widths just displayed gives an upper bound. At those widths, u increases with f, and α_0 is respectively (11/2+15/f)/(9+25/f), 7/11, and (10−6/f)/(15−3/f), all nondecreasing for f>=38. Since F_0 decreases separately in u<1/2 and in α_0, and G decreases with u, substitute f=38. The resulting exact rational upper pairs are below (6,6), (7,7), and (9,9) respectively. Direct upper rational bounds in order are (5.890,5.126), (6.513,5.618), (7.430,6.325), all strictly checked by clearing the denominators. This contradicts the actual charged inequality in every first region.

## Region b>=4f: batches and exact slot inequalities

Use the same genuine three uniform batches T=floor((b−3)/(f+3)), k=3T, b_0=b−3T as in the original proof. We always have T>=3: if f>=12 use b>=4f, otherwise use b>=150. The source needs b_0>=2d. For f>=8,
 b_0>=b f/(f+3)>=4f²/(f+3)>=2(f+3),
where 2f²>=(f+3)² starts at f=8. For 3<=f<=7 we use b_0>=b/2>=75>=2(f+3). The exact compatibility loss satisfies r_g=(d+Tf−b_0)_+<=f since b_0>=Tf+3. Thus 2r_g<=Tf and the sum of the other two losses is <=2f<=2d: precisely the same archived genuine rank-one domain and extension gates are verified with the new threshold.

After multiplying the charged bound by u, its right hand side is at most (max{(1+u)u+1/α_0,(1+u)^2}). There are two exact lower bounds on ku:
 (i) ku >= (3f/(f+3))(b−f−6)/(b+3),
 (ii) ku > 3T/[(1+3/f)(T+1)+6/f].
The first follows from T>= (b−f−6)/(f+3), the second from b+3<(T+1)(f+3)+6. The second increases with T and f.

- f=3: (i) gives ku>=47/34. Use u<=1/51, α_0>=73/99; both (1+u)u+1/α_0 and (1+u)^2 are strictly below 47/34.
- 4<=f<=7: (i) gives ku>=(12/7)(137/153). Use u<=7/153 and α_0>=43/59; both upper terms are strictly below this lower bound.
- 8<=f<=13: T>=9, so (ii) gives ku>54/29. Use u<=13/153 and α_0>=209/292; both upper terms are below 54/29.
- 14<=f<=23: T>=5 gives ku>35/18. Use u<=23/153 and α_0>=199/287; both upper terms are below 35/18.
- f>=24: T>=3 gives ku>36/19. Use u<=1/4 and d/b<=(f+3)/(4f)<=9/32, whence α_0>=78/119. The two upper terms are at most 5/16+119/78 and 25/16, both below 36/19.

All α_0 bounds in the finite-f groups use that α_0 increases with b and decreases with d; values were taken at b=150 and the maximal d of the group. These rational comparisons contradict the charged inequality. This proves the true floor in the whole stated high region for b>=150. The separately established physical f=1,2 proof applies for all b>=150 as well (actually b>=28 and b>=80 respectively). The independent archived half-anchor synthesis can be used for the corresponding ceiling where its hypotheses apply; this floor strengthening alone is not a b<2600 ceiling proof.
