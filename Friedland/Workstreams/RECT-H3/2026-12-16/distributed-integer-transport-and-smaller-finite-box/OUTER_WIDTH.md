# G72: reduce the effective outer-width exponent from 12 to 6 for a>=9

**M (relative to the genuine finite inequalities in the pinned effective outer-width proof).** For every strict long-third format with a>=9, full actual critical tangent rank holds if b>=(100a)^6. Keeping the preceding b>=(100a)^12 bound for 5<=a<=8, and the pinned first-axis cutoff a>=10^8, any remaining exception satisfies b<10^60. This is a smaller explicit box, not elimination of the finite remainder.

Use EFFECTIVE_OUTER.md of effective-finite-box at main c069511981b6d07b9545068d843f1fb0402af816, with the same notation. Its finite geometric inequalities (2), (4)–(8), actual five-row specialization and collapsed-node interpolation are unchanged. We give the substitutions, including all places where the stronger previous assumption was used. In this document A=a-1, d=E-b, delta=d/b, beta=(c-b)/b, and m,H are the genuine contact dimensions, not the owners of G71.

## 1. Numerical bounds for a>=9

The function log(100a)/(a-1) decreases for a>=9, by differentiating. Therefore (100a)^(6/A)<=900^(3/4)<165 (900^3<165^4). If b>=(100a)^6, then
  b^(1/2-1/A) >= (100a)^3/165 > 6000a^3,
  b^(1-1/A) >= (100a)^6/165 > 6*10^9 a^6.
Also b>=10^12 a^6, sqrt(b)>=10^6 a^3, 2a^2/b<=2*10^(-12)/a^4. In particular all estimates requiring b>1000a^5, b>4000a^6, or r>1000a^7 follow, using r>ab/2.

## 2. Low ratio: delta<=.076

Use exactly the pinned sum-of-axes theorem and d<=9 closure giving d>sqrt(b), and the old-code inequality
  H>=d/(20a^2 b^(1/A))-a.
The latter uses rho=floor(b/4), rho>=b/5, r>ab/2 and the floor bound floor(d/A)>=d/a; the new sqrt(b) bound is more than enough for the floor inequality and the size hypotheses. Hence H>299a>200a. All finite five-row movement inequalities of §1 of EFFECTIVE_OUTER apply: alpha>29/40 follows from c/L=a/(1+delta+theta/b)-1 and a>=9; H-m<um/alpha implies m>100a since u<=.076. The ratio M/m>.99 follows. The exact lower bound
  ku >= (2-4delta-2/b)(1-(a-1)/(d+1))/(1+(a-2)/b)>1.69
holds since sqrt(b)>=10^6a^3, delta<=.076. Thus the same contradiction with (1+u/alpha)(1+u alpha)<1.19 holds.

## 3. Nodal inequalities and near diagonal

For delta>.076 keep the finite nodal notation and estimates of §2. They require only s>=floor(a/2), h_c>=1, t=a-1-s>=1, and the degree/rank hypotheses proved there; the bound k-z<4 follows from N<=2a and r>ab/2. The small error is C=2a^2/b.

For beta<1/(10a), the same bounds on r/b and r/c, h_c=t, F<=.526, and ell<=s/(s+1) of §3 hold: the floor estimates use a^2/b<10^-12, and the row-module determinant argument is format-independent. Consequently b-k<12a^2 and m<14a^2, exactly as in that section. Since d>=ab/4, the old-code inequality gives H>=b^(1-1/A)/(100a) by §1 here. The contact inequality implies for T=c-L,
  T <= rm/H <= 1400a^4 b^(1/A).
Instead of requiring the narrower four-owner gate which is quadratic in T, apply G71. We have
  200a(a+T) <= 200a^2+280000a^5 b^(1/A) < b,
since b^(1-1/A)>6*10^9 a^6. This is the decisive substitution in the old near-diagonal proof.

## 4. Off diagonal

For beta>=1/(10a), delta>.076, the same old-code lower bound, now keeping its true exponent, yields
  H>=b^(1-1/A)/(500a^2).
Indeed .076/20-.002=.0018 and .0018 b^(1-1/A)>a^3 by §1. The contact inequality and c-w>=c-L>=b/(20a), r<=ab, give
  m>=b^(1-1/A)/(10000a^4)>600000a^2.
This replaces the old lower bound (7), which was much stronger than needed.

The nodal contradiction in §§4a–4b of EFFECTIVE_OUTER only needs m>3000a^2+a+4. It now follows from the displayed bound. For completeness its other numerical gates hold as follows:

- In §4a, for Delta>=.01, (5)–(6) and C<.076/(10a) unchanged. With 1-F<.076 the decomposition estimates remain valid. In the branch y>beta the same estimates D<40a^3/b, 1-F<20a^3/b, K<40a^3/b imply y-beta>=.01-40a^4/b>.005 and D<1/2. Also 1-ell<=100a^3/b, hence kD<1600a^6/b<1 and k(1-ell)<4000a^6/b<1. Thus the same integer collapsed-node condition holds. The two-point interpolation gate uses D_b<=20a^3, D_c<=21a^4, k<=40a^3, so 2D_b<b, 2D_c<c, and k(D_b+D_c)<1000a^7<r. These inequalities follow from §1.
- In §4b, Delta<.01 forces t=1 by the same gap estimate t-1-1/t-a^2/b>.01 for t>=2. The ratio approximation error a^2/b<10^-12 is well smaller than all the displayed margins .01, .004, .4. Hence the same a<=14, delta<.256, disjoint-node test and score lower bounds apply. Explicitly .004 delta/2-a^2/b > .000151 > C for delta>.076; in the last subcase delta>1/(s+1) we have h=s-1>=2, (h delta)/2>= (s-1)/(2(s+1))>=1/4, so delta(h delta-a^2/b)/2-.01delta>C. The other fixed positive score contradictions likewise hold. No previous threshold (100a)^12 is necessary here.

Thus the same nodal alternatives are impossible: either the incidence has been excluded directly or b-z<=3000a^2+4 and m<=L-z<=3000a^2+a+2, contradicting m>600000a^2.

## 5. The new box

Combine with the pinned EFFECTIVE_FIRST.md cutoff a>=10^8, four-row/short-third/diagonal proofs, and the original outer theorem for 5<=a<=8. Remaining possible exceptions satisfy
  5<=a<10^8,  L<c<(a-1)(b-1),
  b<(100a)^12 for a<=8; b<(100a)^6 for a>=9.
In both cases b<10^60 (800^12<10^36<10^60). All short and diagonal cases keep their previous proof status. The G71 near-diagonal condition further removes candidates inside this new outer box.

This is a quantitative re-use of the pinned geometric inequalities, not a new independent audit of every archived geometric lemma. No exception is asserted to exist; no unrestricted H3 or Lean acceptance is claimed.