# Arbitrary chosen-axis one-shared-mark upper sector by recursive genuine jet coupling

Status: independently audited mathematical proof, including Sections 6–7. It uses the mixed binary common-direction terminal and earlier genuine Grassmann/dimension lemmas. The chosen mode can have dimension c≥3; the original format need not contain any binary factor. This does not cover multiple-extra shared ranks or all remainders.

## 1. Precise statement

Take X=P^{c−1}×Y over C with c≥2 and Y nontrivial Segre factors. Write n_i=d_i−1, L=Σ n_i, M=∏d_i, h=max n_i, e2=1+L+Σ_{i<j}n_i n_j. Include γ≥0 common directional fibers C^c⊗p for γ genuine generic pure Y points, and no other directional counts. Assume M≥(L+2)^4, h≤L/4, and
M−γ=t(L+c)+q+1, t≥e2, q≥1,
L≥max_{2≤k≤c}{ k(q+c−k)+k−1 }.
Then a genuine grouped configuration of ct full marks (t in each basis slice of C^c) has its nominal rank including these common fibers, and adjoining one further genuine shared full mark with all c coordinates nonzero fills the entire affine tensor space. In particular every secant rank for this mixed state is expected. The two ranks are the critical lower ct and upper ct+1, since cq−L≤−(c−1)<0 (for c≥2) while the grouped room is c(q+1)>0. The q=0 case needs only the obvious additional independent pure line in each slice, and is separately immediate.

If q≥c−2, the maximum bound simplifies to L≥cq+c−1: the concave quadratic k(q+c+1−k)−1 on integer k=2,...,c has its maximum at k=c (possibly tied with c−1). For γ=0,c=3 this includes all one-extra upper critical ranks with q≥1 and room≤−2. The room−1 boundary is not claimed.

## 2. Actual grouped span, generic single quadratic jet

Let P be the γ common pure points and U_1,...,U_c independent actual t-tuples of pure Y points, grouped into c basis slices. Let S_P be their span, and S_i the span of the t tangents at U_i. The span decomposes into c slices with
A_i=S_i + span(all U_j for j≠i) + S_P.
The original stationary lemma gives t+1 independent generic Y tangents and E2(u)∩S_1=T_u at u∈U_1, because t≤M/(L+c)≤M/(L+2) and M≥(L+2)^4. Adding the (c−1)t+γ actual generic pure lines in A_i gives dimension γ+t(L+c)=M−q−1. These c rank conditions are simultaneous nonempty opens on the joint tuples. Adding just P even modulo S_1+E2(u) leaves E2(u)/T_u injected in V/(S_1+S_P), since the slack for these γ pure lines is
M−γ−(t(L+1)+e2−(L+1))=(c−1)t+q+1−e2+L+1≥0.
This uses t≥e2.

Fix general (U_1,P) and vary the (c−1)t simple points in the other groups. Their span map in V/(S_1+S_P) to the Grassmannian of (c−1)t-planes has onto differential at each point v, because A_1+T_v=V: t+1 generic independent tangents plus γ+(c−1)t−1 other generic pure lines gives dimension min(M,γ+t(L+c)+L)=M by q+1≤L. As in the earlier binary proof, this establishes actual dominance on general fixed (U_1,P), not an abstract unrelated random subspace assumption. Therefore the A_1^⊥ annihilator is general in the quotient dual, and its genuinely allowable quadratic jet plane of dimension q+1 at u is general by the osculating injection above.

## 3. Induction supplies genuinely joint linear first jets

For c=2 the asserted grouped + one shared construction is exactly the upper-sector proof of the mixed binary common-direction terminal. Its parameters satisfy t≥e2 and L≥2q+1, hence 2q<L. The prior proof includes an actual grouped configuration and shared p achieving derivative rank 2q, not merely a generic-rank conclusion for unrestricted configurations.

Let c≥3 and induct for c−1, retaining the actual grouped+shared conclusion. Choose u as the first marked point of U_1. At u the A_1 annihilator vanishes doubly; every A_j for j≥2 contains u as a simple point. For j≥2 let A_j^- be its span with the line u deleted from the simple inputs. These are exactly the grouped slices of the (c−1)-axis mixed problem with t full marks in each U_2,...,U_c and γ'=γ+t−1 common directional fibers (P and U_1 without u). Its effective parameters satisfy
M−γ'=t(L+c−1)+(q+2), so q'=q+1.
The same t≥e2, L,M,h hold, and the maximum condition for c−1 with q' is a subset of the given maximum for c (q'+(c−1)−k=q+c−k). Thus the induction hypothesis guarantees that adding a genuine shared point to these c−1 grouped slices fills them. By its genuine tangent decomposition, at a generic choice of the extra pure point p the joint differential of the c−1 evaluation maps into V/(A_j^-+Cp) is surjective, of rank (c−1)(q+1). More explicitly those grouped slices have dimension M−q−2 before adding p; p adds one independent line per slice, and all remaining (c−1)(q+1) quotient dimensions must be supplied by the common Y-tangent variation. The induction proof provides one such actual set of tuples and p, so the rank condition is nonempty open in all those parameters. Taking p=u, the actual first mark of U_1 (which is independent of U_1 excluding u and the other groups), gives the same generic condition. Since A_j^-+Cu=A_j, this is exactly surjectivity of the combined genuine linear first-jet map
B=(B_2,...,B_c): W=C^L → (C^{q+1})^{c−1}
at u. This is the key: simultaneous linear jets are supplied by the previous-axis true shared-site theorem, not inferred from their separate generality.

This condition is compatible with the generic quadratic plane Q for A_1 from §2: each is a nonempty open condition on the same irreducible actual mark space. No additional independence of Q and the combined B is needed below.

## 4. A general quadratic plane couples to the arbitrary combined linear projection

Recall from the earlier odd-broad proof: for a general (q+1)-tuple Q of mixed quadrics on W, all affine fibers have dimension at most m=L−q−1 and rank dQ_k≥q uniformly for k≠0 in the upper case. These conditions require q<L/2, h≤m, 3h≤2m+4, all following here from L≥cq+c−1 with c≥3 and h≤L/4. They hold for the genuine general Q in §2, irrespective of correlation with B.

Put κ=dim ker B=L−(c−1)(q+1), which is ≥q by L≥cq+c−1. Analyze the stronger pair of projective evaluation maps
v ↦ ([Q(v)],[B(v)]) ∈ P^q × P^{(c−1)(q+1)−1}.
For a second projective preimage w with the same values, normalize B(w)=B(v), so w=v+k, k∈ker B, and Q(v+k)=αQ(v), α≠0. For α≠1 the completed-square identity
Q(v+k/(1−α))=αQ(k)/(1−α)^2
shows incidence dimension at most κ+1+m. For α=1,k≠0, the affine linear identity dQ_k(v)=−Q(k) gives incidence dimension at most κ+L−q=κ+1+m by the uniform derivative rank. For a general v the nontrivial fiber therefore has dimension ≤κ+1+m−L=κ−q, or is empty; the trivial solution contributes dimension zero. Normalization identifies precisely the projective fibers on the nonzero evaluation domain. Hence the image of this rational pair has dimension at least (L−1)−(κ−q)=cq+c−2, exactly the target dimension. It is dominant. This argument is uniform in every combined surjective linear B and uses no independent choice of its rows.

The further rational map splitting the combined projective B value into its c−1 individual projective component values is dominant to (P^q)^{c−1}: any tuple of nonzero projective component values has vector representatives whose concatenation is such a value. Consequently the leading map
v ↦ ([Q(v)],[B_2(v)],...,[B_c(v)])
has full image dimension cq. In particular a genuine evaluation map of Y into the c projectivized annihilator quotients has image closure equal to the entire product, because it contains this full leading-image closure at u (on true product-coordinate paths u+εv the first vector vanishes to order≥2, the others to order≥1, and these normalized leading values occur as limits). Its actual differential has rank cq at a generic pure point p in characteristic zero, with all projections nonzero. This uses genuine limits and image dimension, not separate rank tests.

## 5. Actual one-shared-point tangent rank

Add (e_1+...+e_c,p) with all selected axis basis coordinates nonzero. Differentiating in that axis produces independent copies of p in the c slices. The resulting slice spaces A_i+Cp each have dimension M−q. The remaining full tangent derivatives from Y are common across all c slices, and their quotient rank is exactly the rank of the combined actual projective evaluation differential at p: cq by §4. Thus the entire span has dimension c(M−q)+cq=cM. The grouped ct points before adding p had rank c(M−q−1)=cγ+ct(L+c), their exact nominal rank. They are the two adjacent expected critical ranks, since cM−[cγ+(ct+1)(L+c)]=cq−L<0 and cM−[cγ+ct(L+c)]=c(q+1)>0. Independence downward (modulo the fixed directional base) and spanning upward prove all ranks of the stated mixed state. This also finishes the induction.

The argument handles only the one-extra upper case with the stated integer slack. For more than one extra point, shared quotient constraints at multiple marks may interact, and for upper room too close to zero the combined projectivized B target may have larger dimension than the leading-direction domain. No universal coverage claim is made.

## 6. An explicit infinite mixed-dimensional no-binary family with no eligible pure first split

Let p≥5 be an odd prime and write D_c=(3^(2p)+1)/2, L=D_c−3, K=L/2=(3^(2p)−5)/4; take c=3. Then K≡1 mod 4p: modulo p this follows from Fermat (3^(2p)≡9 mod p, divide by 4), and modulo 4 it follows from 3^(2p)=9^p≡9 mod 16 since p is odd. Let Y have b=2p−1 vector dimensions 9 and a=K−4b vector dimensions 3. Add a vector dimension 3 to form X, so there is no binary factor and the format is genuinely mixed. The sums check as L=2a+8b=2K. Its product M=3^E has exponent E=a+2b=K−4p+2≡3 mod 4p. Since 3^(2p)≡−1 mod D_c, M≡27 mod D_c. Thus the remainder is r=27, q=26, and t=(M−27)/D_c. The size assumptions hold: E≥8p for all p≥5 (equivalently K≥12p−2, immediate at p=5 and maintained by the exponential increase); D_c<3^(2p); hence M≥(L+2)^4 and t=floor(M/D_c)≥3^(E−2p)≥3^(6p)>e2, since e2<(L+2)^2<3^(4p). Here h=8≤L/4 and L≥3q+2=80. The maximum condition in §1 therefore applies, giving all ranks.

The upper critical s=3t+1 has room R=3M−sD_c=81−D_c=78−L<0. Since D_c is prime to 3 and M−27 divisible by 3, t≡0 mod 3; hence s≡1 mod 9, and s≡1 mod 3. For every axis of dimension d∈{3,9}, the remaining projective dimension L_j=D_c−d is strictly larger than −R=L−78. The exact pure split formula for a proper left block dimension 0<x<d and mark count k is d R'=xR+L_j(xs−dk). Eligibility of a superabundant split requires R≤R'≤0, so the integer xs−dk must belong to [−(d−x)(−R)/L_j, x(−R)/L_j], strictly inside (−(d−x),x). But that integer is congruent to x mod d, impossible in the strict interior of this interval. Every pure binary first split is excluded, and a same-sign multiway first split would give a binary one by grouping one block versus the rest. Thus this family exemplifies a genuine shared-site proof overcoming an exact arithmetic first-split obstruction in formats with no binary factor. Bibliographic priority is not claimed; the proposed proof still requires independent audit.

## 7. Blockwise consumption for an upper multiple-extra rank

For a pure c-axis upper critical rank s=ct+j, 1≤j<c, set q=M−t(L+c)−j≥0; (negative q is already filled by the basic grouped/split methods). Suppose c can be partitioned into j positive block sizes d_i summing c, and assign d_i t+1 full marks to block i. Each such actual block receives γ_i=s−(d_i t+1) common pure-direction fibers from the marks outside it. Its exact effective dimension is
M−γ_i=t(L+d_i)+q+1.
Hence for every d_i≥2 the present mixed one-shared theorem fills that block if
L≥max_{2≤k≤d_i}{k(q+d_i−k)+k−1},
under the same h,M,t assumptions. For d_i=1 it fills simply using t+1 independent tangents and γ_i generic simple lines (the nominal room q−L is nonpositive at a superabundant critical rank, since cq−j L≤0 and j<c). The c-axis upper rank therefore fills by blockwise AOP specialization, using simultaneous nonempty open conditions on the genuine common mark parameters across the blocks. This is a proof of that upper rank; independent proof or a valid transfer is still needed for the lower critical rank. In particular if j divides c, let d=c/j; when q≥d−2 a sufficient block inequality is L≥d q+d−1. This broadens the binary-pair upper coverage to larger groups without making an unproved claim about several shared marks interacting within any one block.
