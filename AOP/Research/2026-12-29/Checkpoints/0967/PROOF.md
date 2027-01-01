# Actual ternary one-row-owner projection: exact low-count marked ranks on broad gates

2027-01-01 JST. New exact structural marked rank lemma for (3,B,C), one actual row owner (m=t+w=1), independent column owner list n=t+v<=C. Extends low-owner range outside CP0899 (requires m,n>=3) using accepted complete binary marked ranks CP0883; no numerical rank scan, no arbitrary projected matrix or relative position assumptions. Proof still requires independent audit. No universal AOP/Lean. Distinguish remaining mixed intermediate window.

## Exact theorem
Let B,C>=1, t,u,v,w nonnegative, t+w=1, n=t+v<=C (thus t=0 or1). The true affine tangent/fiber format has ternary A-axis radial aux u, B-direction aux v, C-direction aux w. Write
 D_in=B(2C-v)-2t,
 D_out=(B-1)(C-t),
 D=D_in+D_out=3BC-C-nB-t.
Define the **actual** complete binary marked rank function B2(B,C; t',u',v',w') from CP0883. Let
 R_in=B2(B,C; 0,u+t,v,0)-Bv-2t,
 R_out=min(u,D_out).
Then:
- if u>=D_out (= outside scalar evaluation injective), exact ternary affine rank is 3BC-D+D_out+R_in;
- if R_in=2u (= inside binary evaluation surjective), exact ternary affine rank is 3BC-D+R_in+R_out;
- otherwise the same latter expression is a true lower bound, and actual rank increment above 3BC-D has upper bounds min(3u,D,R_in+D_out,2u+R_out). Do not assert exact in this remaining window.

When v=0 or v>=2 and m=t+w=1, CP0883 gives R_in=min(2u,D_in), so these exact conditions cover ALL u if 2 D_out<=D_in, equivalently
             2C >= B(n-3t)+4t.
In particular t=0,v=n>=2 covering independent column owner lists with C>=Bn/2; t=1,v>=2 all u if 2C>=B(n-3)+4 (especially n=3 always). Without the all-u condition, individual u<=floor(D_in/2) or u>=D_out still exact. For v=1, binary same-axis one nonradial owner formula gives R_in=2u whenever u+t<=BC-B; if t=1 then C>=2 and D_out=(B-1)(C-1)<=B(C-1)-1, so all u exact. If t=0 and v=1, transposition permits C>=B since both m=n=1, thus all u exact. v=0 also falls in all-u under t=0,1. Repeated previous known CP0857/CP0918 small-owner cases not counted as new region. The meaningful broad new scope m=1,n>=3 and complementary dimensions/individual u as above.

## 1. True pre-radial exact short sequence
One row owner is an actual pure core x0⊗y0 in A⊗B. It comes from either the sole ordinary t=1 (same x0,y0 and actual z0 shared in col list) or a sole C-direction aux t=0,w=1. All v other B-direction aux have independently generic actual pure core x_j⊗z_j, j=1..v, with the t ordinary z0 if present. Since n<=C, these n z vectors are independent (true nonempty generic open). Fix their actual values, y0 nonzero, x0. Set W0=ann(x0)⊂A^*, dimension2. Choose splitting A=<x0>⊕A' and covector λ0 with λ0(x0)=1, λ0(A')=0, so every conormal H uniquely F+λ0⊗f, F W0-valued, f=H(x0,−,−) scalar bilinear. For other owner x_j=a_j x0+x'_j, x'_j∈A' nonzero in actual generic open, x'_j vary independently (literal original lines). 

Before u A-axis radials, actual whole C-direction owner constraint requires f(y0,−)=0. If t=1, its genuine full B arm with x0,z0 also requires f(−,z0)=0. Thus f belongs to genuine scalar matrix space E_out=(B/<y0>)^*⊗(C/<z0>_t)^* of dimension D_out=(B−1)(C−t). For every other B-direction aux j, actual full B arm imposes
            F(x'_j,−,z_j) = −a_j f(−,z_j)
as a linear form on B. Because these v distinct actual z_j are independent (also independent of z0 if present) and x'_j nonzero, for every f in E_out we may choose each F(−,z_j) separately satisfying this linear contraction equation, extend arbitrarily to other C directions. The only remaining ordinary condition if t=1 is full A arm H(−,y0,z0)=0: scalar part already zero and choose F(−,y0,z0)=0, compatible with other independent z_j. Thus projection H↦f from actual pre-radial conormal is onto E_out.

Its kernel consists of W0-valued F with precisely v B-direction physical fibers of **binary** factor A' (the actual x'_j,z_j), plus t full binary radial at the genuine y0,z0 mark if ordinary present. Row constraint automatic; ordinary same x0 column constraint automatic on W0. These binary labels are freely generic in actual parameters: x0 fixed, x'_j projections independent variable binary lines (choose original x_j lifts), distinct z_j generic pure points, and if t=1 y0,z0 freely generic as ordinary label. No extra constraints situate this binary node in a special nongeneric order. CP0883 actual rank before u is v B+2t: v independent col constraints of width B, and t=1 actual binary radial at z0 independent outside their col span. Thus kernel E_in dimension D_in=B(2C-v)-2t. Exact short sequence of genuine conormal spaces
       0 -> E_in -> E_pre -> E_out -> 0
gives D=3BC-C-nB-t, base actual rank C+nB+t, equal raw non-radial count. No independent arbitrary scalar/matrix owner assumption.

## 2. Genuine same-label evaluation and cases of exact rank
For actual u A-axis auxiliary core pure labels y_i⊗z_i independent of all preceding distinct labelled points, full A radial imposes H(y_i,z_i)=0. Let evaluation map E:E_pre→(A^*)^u. Projection of its outputs to scalar quotient by W0^u is f→(f(y_i,z_i))_i on E_out. These projected actual core products in (B/<y0>)⊗(C/<z0>_t) span the scalar dual matrix space as the actual y,z vary, so generic scalar evaluation rank R_out=min(u,D_out) by successive pure spanning. This is a nonempty open on the SAME actual label tuple. Restriction of E to E_in is exactly binary radial evaluations on those SAME actual u new labels, in addition to t earlier genuine binary radial labels and v genuine binary B-fibers. CP0883 exact rank implies R_in as given. Its nonempty generic rank open in actual binary labels pulls back to nonempty open of original actual ternary labels (literal projected x_j arbitrary, other y,z unchanged). Intersect scalar and binary rank opens in irreducible physical tuple; both hold simultaneously. No need select independent false copies of the u marks.

If scalar eval injective (u>=D_out), ker E must have f=0, hence ker E=ker(E|E_in); dim ker E=D_in−R_in. Therefore rank(E)=D_out+R_in. If binary eval onto W0^u (R_in=2u), any outside scalar image can be lifted via short sequence and evaluation, and any W0-valued output can be added using E_in. Rank exactly 2u+R_out. In general, the image projects onto scalar image and contains the actual binary image, so rank(E)>=R_in+R_out, may be strictly larger due to coupled f in ker scalar evaluation. Upper <=3u,D; also <=R_in+D_out by domain extension and <=2u+R_out by output projection. No independence assertion of these potential cross terms.

## 3. Arithmetic consumption of CP0883
For v=0 or v>=2 (and v<=C−t), the binary t'=0,w'=0 node has m'=0,n'=v neither equals1. CP0883 paired-strip theorem gives B2=min(2BC,vB+2(u+t)), so R_in=min(2u,D_in). Exact for u<=floor(D_in/2) or u>=D_out. If 2D_out<=D_in guaranteed all u; equality algebra gives 2C>=B(n−3t)+4t. 
For v=1, true binary few-owner formula B2=2min(BC,u+t)+min((BC−u−t)_+,B). Thus R_in=2u while u+t<=BC−B. For t=1, C>=2 and D_out=(B−1)(C−1)<=BC−B−1, all u covered. For t=0,v=1, transpose if needed so C>=B (both original owner counts 1), then D_out=(B−1)C<=BC−B; all u covered. If v=0, formula as paired-strip; t=0 gives 2D_out<=D_in; t=1,n=1 also gives it (2C>=−2B+4, for B>=1,C>=1). 
Thus genuine broad low-one-owner exact terminal and explicit true bounds otherwise. In intermediate window when neither condition, the outside kernel may map to W0^u/actual inside image; evaluating that actual coupled rank is a separate physical task. We do not infer expected rank merely from binary and scalar counts. 
Transpose gives symmetric n=1,m independent with dimensions exchanged. When both m,n small or B,C collapsed, previously accepted exact formulas remain preferred; this theorem mathematically includes some overlaps, no duplicate rank novelty. Exact marked actual ranks only inside proven branch. Source CP0883 complete all binary marked formula (including one owner's line) and CP0899 actual ternary independent owner lists as contrast. 
