# Actual ternary two-row-owner projection: exact low-count marked rank gates

2027-01-01 JST. Additive extension of one-row-owner projection proof SHA89222417cf7a10316790c6b0107a028b505b483e22ccd65532bc3eefd6ad411b, but independent elementary scalar projection, no binary evaluator needed. Low independent row-owner m=2 outside CP0899. No numerical rank scan, no Lean or universal AOP claim; independent audit required.

## Exact theorem
Take (3,B,C), t ordinary tangent owners and aux u (A direction), v (B direction), w (C direction). Let m=t+w=2<=B and n=t+v<=C. Then t∈{0,1,2}. Number actual two row owners i=1,2, with a_i=1 if ordinary (shared column owner), else 0, a_1+a_2=t. Define
    D_in=B(C-v)-t,
    D_i=(B-1)(C-a_i)−(t-a_i),   i=1,2,
    D=D_in+D_1+D_2=3BC−2C−nB−t,
    R_in=min(u,D_in), R_i=min(u,D_i).
Then actual affine rank is
    3BC−D + R_in+R_1+R_2
whenever u<=D_in (inside scalar evaluation onto) OR u>=max(D_1,D_2) (both outer scalar evaluations injective).
Otherwise it is a true lower bound, with corresponding rank increment upper bounds min(3u,D,R_in+D_1+D_2,u+R_1+R_2). Unproved intermediate coupled-image window explicitly retained. Transpose gives n=2,m independent.

Exact for ALL u if D_in>=max D_i; in particular:
- t=0: C>=Bn.
- t=1: C>=B(n−1) (B>=2 implies maxD_i=(B−1)C−1).
- t=2: C>=B(n−3)+2 (especially n=3 covers all physical C>=3).
The theorem also gives individual u exact outside middle interval without these all-u inequalities. If some parameters overlap old exact gates, reuse rather than claim novelty. Unit factors legitimately collapsed by prior matrix rules.

## 1. True physical rank before A-aux evaluations
The actual two row-owner core labels x_i⊗y_i (from t ordinary and w C-fibers) have independent x_1,x_2 in ternary A and independent y_1,y_2 in B, generic actual labels. The n actual column labels z_j from t shared ordinary and v other B-fibers are independent in C. Fix these labels in nonempty generic opens. Choose any x_3 completing x1,x2 to actual A basis, with dual λ1,λ2,λ3. Genuine pre-u conormal H=λ1 f1+λ2 f2+λ3 F (scalar bilinear forms f1,f2,F on B×C). Full C-direction row owner i requires f_i(y_i,z)=0 for all z. If that owner is ordinary, full B-direction arm requires f_i(y,z_i)=0 for all y. Its genuine full A arm additionally requires all H(y_i,z_i)=0; for the other outer scalar f_j (j≠i) this is one additional pure evaluation, and F(y_i,z_i)=0 is another. No assumption of independent shared ordinary x: same x_i across row/col.

Thus outer scalar f_i belongs to E_i=(B/<y_i>)^*⊗(C/<z_i>_{a_i})^*, vanishing at the other t−a_i genuine ordinary pairs. As these other pairs number≤1 and are independent in each factor from own y_i (and own z_i if a_i=1), the one additional projected pure constraint, if present, nonzero. Hence dim exactly D_i. For each of v other B-direction aux actual label x_j,z_j, x_j=b1_j x1+b2_j x2+b3_j x3 with b3_j!=0 on generic open (not in span row owner x's). Its actual full B arm imposes
      F(−,z_j)=−(b1_j/b3_j)f1(−,z_j)−(b2_j/b3_j)f2(−,z_j).
These v prescribed whole column responses compatible independently because the head z including ordinary columns independent. For ANY outer tuple (f1,f2) in E1⊕E2, choose F to meet these values at v columns and choose F on t ordinary z_i satisfying F(y_i,z_i)=0, extend to remaining C. Thus genuine projection H→(f1,f2) onto E1⊕E2. Its kernel is actual scalar form F vanishing on v-dimensional column span and at t genuine ordinary pure points. Those t constraints independent on B⊗(C/Z_v): choose their independent projected z_i and nonzero y_i, so D_in=B(C−v)−t. Exact rank pre-u from short sequence
       0 -> E_in -> E_pre -> E1⊕E2 -> 0.
All labels actual literal, no generic owner space alignment. D_out dimensions sum2(B−1)C−Bt, so total D as stated, base rank ordinary/other aux raw parameter C*2+nB+t.

## 2. Actual u aux marks and exact evaluation
Each actual u independent A-direction pure radial label y_l⊗z_l imposes H(y_l,z_l)=0. Decompose into same scalar 3 components. On any fixed actual linear subspace E_i of scalar bilinear forms, independent general physical pure pair evaluations attain min(u,dim E_i) by successive pure spanning of its dual (pure basis products span entire dual ambient and thus its quotient). Same on E_in. All these scalar rank conditions nonempty opens in SAME actual u pure labels (fixed preceding data, no independent copies), finite intersection. Because E_pre→E1⊕E2 onto, the combined evaluation modulo λ3 outputs has rank R_1+R_2 exactly: the two domain components independent, outputs separate coordinates, although evaluation marks SAME. Restriction to E_in rank R_in. 
If u<=D_in, scalar inside eval is onto its u-dimensional output complement, any outer scalar output can be extended to full desired inside outputs by adding element E_in. Rank=R_in+R_1+R_2 exactly. If u>=max D_i, both outer eval maps injective, any full eval kernel has f1=f2=0; then kernel exactly scalar inside eval kernel, true rank D_1+D_2+R_in. Otherwise cross terms from nonzero outer kernel may contribute to residual scalar output; lower/upper as theorem, no claim of their actual maximal rank. This provides generic rank on common actual open (source labels independent general as above).

## 3. Arithmetic domains
D_in>=max D_i exactly closes all u; t=0 both D_i=(B−1)C and D_in=B(C−n), inequality C>=Bn. t=1 ordinary own row D_1=(B−1)(C−1), other row D_2=(B−1)C−1; D_2>=D_1 for B>=2, condition C>=B(n−1). t=2 both D_i=(B−1)(C−1)−1 and D_in=B(C−n+2)−2, condition C>=B(n−3)+2. In t=2,n=3 always satisfied. For t=2,n=2 condition trivially true; overlaps old exact rank sources. Individual u outside gap exact independent of these global inequalities. 
This is a broad actual marked rank theorem for m=2 low owner lists, not arbitrary m>2 or dependent row/col counts. Remaining actual coupled-image rank in intermediate window may require new proof; failure here no defect inference. No official submission or Lean.
