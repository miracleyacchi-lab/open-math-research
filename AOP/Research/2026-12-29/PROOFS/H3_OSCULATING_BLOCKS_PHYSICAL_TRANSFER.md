# H3 osculating blocks plus actual first-order transfer for deep and sparse three-factor ranks

Status: mathematical deduction from the user's archived H3 osculating local rank theorem, with new local physical transfer below. No Lean, no complete AOP claim, no novelty priority. Primary internal source: [Osculating Gale blocks and split-star interpolation](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/osculating-gale-blocks/PROOF.md), blob cc72f3124a66b63dda9ab70d41953a0d6872d4bd, Sections A–B. The construction is distinct from the earlier bidiagonal arbitrary-d theorem: it allows every block's external normal to have any dimension j_l≤a−2 and allows target blocks as narrow as one coordinate.

## Statement

Work over C with vector dimensions (a,b,c), p=a−2≥1, L=b+p, M=ab. Choose block widths B_l≥1 summing to b and integers 0≤j_l≤p. Put k_l=(p+1)B_l−j_l≥1, P=Σ j_l≥p, d=P−p, r=Σ k_l=(p+1)b−P=M−L−d. For every source block l choose a subset T_l of block indices containing l and satisfying Σ_{h∈T_l}j_h=p. Let f_h=Σ_{l:h∈T_l} k_l. For c≤r the generic affine secant at r satisfies

    dim ≥ Mc − Σ_h [ j_h(r−f_h) − (B_h+j_h)(r−c) ]_+.

The untruncated deficits sum to Mc−r(c+L). If all have common weak sign, equality with the expected dimension follows. For c≥r, the expected dimension is attained immediately once below physical limit gives rank L per mark. No conclusion of rank loss follows from mixed signs.

## Initial physical local marks and projected A-arm kernels

Split B=⊕B_l and take k_l arbitrary general pure marks x_i⊗y_i in each A⊗B_l, with independent pure span S_l, dual W_l=S_l^⊥ dim B_l+j_l. The H3 Section B result gives dominant span map to Gr(k_l,A⊗B_l) and genuine rank-open maximal osculating rank for foreign normals N_x^l={F∈W_l:F(x,B_l)=0}. Recall the proof of dominance: fix one mark p_i, and project the other k_l−1 pure points through its affine tangent. The quotient dimension is (a−1)(B_l−1)≤k_l−1, and projected pure vectors span. Thus a dense open has each own tangent plus S_l equal to the full A⊗B_l. On independent S_l the differential of the span map gives the quotient variation of every marked basis vector separately; the checked local tangent-full equals surjectivity of this differential, hence dominance. In characteristic zero this can be seen in a pivot chart by a nonzero Jacobian minor, and the image is dense, which is all that is needed.

For each own mark x⊗y of block l, independently require S_l∩(x⊗B_l)=⟨x⊗y⟩. After holding x,y fixed, project k_l−1 other pure products onto (A/⟨x⟩)⊗B_l of dimension (a−1)B_l≥k_l−1; independent projected pure products witness the claimed nonempty rank open. Intersect over marks with above tangent condition. Thus in Q_l=(A⊗B_l)/S_l, its B-arm has rank B_l−1. A-arm from A/⟨x⟩ onto the further quotient by that B-arm has target dimension j_l+1 and source dim p+1. Put H_i for its kernel dimension p−j_l. For each element of H_i, choose a linear representative X∈A, companion v(X)∈B_l and coefficient functions C_h(X) on native marked vectors with
    X⊗y_i − x_i⊗v(X) = Σ_{h native in l} C_h(X) (x_h⊗y_h).
Such linear choices exist by finite-dimensional splitting. Choice of representative modulo x_i does not affect its foreign normal evaluation.

## Full physical limit without any minimum target width

Perturb every y_i from source block l as y_i(ε)=y_i+ε z_i, with z_i supported in target blocks T_l other than l. Its A-point x_i is fixed. At that mark, subtract the native perturbed radial combination and the B-arm x_i⊗v(X) from X⊗y_i(ε). The zeroth order terms cancel exactly, so dividing by ε gives the actual tangent/modulo-S vector
    X⊗z_i − Σ_{h native} C_h(X)x_h⊗z_h.
Its components are only on chosen target blocks because every native mark uses the same source target set. Evaluation on their original normal spaces gives a linear map H_i→⊕_{h∈T_l−{l}} (N_{x_i}^h)^*. The target dimension is p−j_l, equal to dim H_i. The self-error term with h=i always evaluates zero since F∈N_{x_i}^h annihilates x_i⊗B_h.

To see invertibility on a nonempty actual parameter open for a single mark, set all other z's to zero and fix z_i with any nonzero coordinate in each target block of j_h>0. Hold its native physical marks fixed in a good local chart. In every target h the independent initial physical marks give dominant W_h in Gr(B_h+j_h,A*⊗B_h*) by the above argument. In the open where ev_{x_i}:W_h→B_h* is onto, N_{x_i}^h is a generic j_h-plane in ker(ev_{x_i} on ambient); indeed every such plane extends to a W_h by adjoining any complement on which ev is an isomorphism. The map from this ambient kernel to H_i* given by evaluation at fixed nonzero z_i,h and restriction of the A variable is onto. Therefore independently generic target normal planes give a combined onto/isomorphism pairing on H_i (can choose their j_h covectors mutually independent). This proof requires only a nonzero z-coordinate, not a lower bound on B_h. Distinct target blocks vary independently over their genuine local pure parameters. Thus each single-mark invertibility is a nonempty rank-open on the common irreducible physical parameter space including z, and these finitely many opens intersect. Also intersect all local and foreign evaluation ranks already required. Arguments can be phrased on charts for intersection kernels; nonzero minors are independent of the chart.

At ε=0 original quotient tangent fills Q_l and has B_h-dimensional foreign projection x_i⊗B_h in each other block by rank(B) below (or a generic contraction witness). Its dimension is b+j_l. The newly exhibited p−j_l actual rescaled vectors project invertibly to the missing normal complements exactly in targets T_l−{l}; they do not meet other blocks. The point span S(ε) has fixed dimension, so identify its nearby quotients in a fixed pivot chart. With the persistent b+j_l vectors, these rescaled vectors give L=b+p independent limit directions. Every physical quotient tangent has dimension at most L, since the affine single-point tangent has dimension L+1 and contains the point. Hence this is its full limit: entire Q_h in target blocks T_l, and foreign contraction image in all others. A nonzero minor after assembling these explicit vectors at the limit stays nonzero for actual nonzero ε. Thus the proof does not conflate the limit with the unperturbed tangent or fabricate independent block-space variables.

## Last factors and osculating rank

For c≤r choose a full rank last matrix Z and Gale rows G spanning its kernel, with g=r−c. For a tangent tuple in the displayed limit each normal space is a direct sum of N_{x_i}^h for unfilled blocks h, and zero for filled blocks. Exactly r−f_h marks are unfilled in block h; such A-factors are foreign to h. Modulo S(ε)⊗C^c the dimension of the conormal of the limit span is the sum of Gale kernels in each block. The rank in block h is generically A generic full-rank Gale row space contains none of the standard coordinate vectors, also a nonempty open because g<r. Thus each physical last factor can be assumed nonzero simultaneously with the rank witnesses.
    min(j_h(r−f_h),(B_h+j_h)g).
This follows from the original H3 osculating Section B result with actual local W_h and generic external A-points/columns of G. The selected external labels are independent of that block's own pure points; their x coordinates may range independently for this individual block. Its rank condition is another nonempty open on the same initial local points and G, hence simultaneously compatible with the finite physical perturbation opens. Rank-g G and independent S(ε) are open, so the displayed lower bound follows.

For completeness that rank(B) uses the special Hankel W_h with matrix entries F(w)_{i,k}=w_{i+k} in rows i=0,...,j_h and columns k=0,...,B_h−1 (other rows zero). Taking x as the coefficients of (T−α)^j_h gives N_x^h the j_h-jet space at α in the dual of degree <B_h+j_h polynomials. For general nodes α_i and Gale columns γ_i in C^g, the sum of these jets⊗γ_i has rank min(Nj_h,(B_h+j_h)g). The archived proof inducts on j_h: take q=floor((B_h+j_h)/j_h) points in each coordinate group, use Hermite independence, then quotient each group coker of dimension f=(B_h+j_h)-q j_h. Coalesce its base group at a distinct β_l≠0 and extra points at zero. Dual residual row factors are (T−β_l)^{q j_h} times polynomials of degree <f modulo T^{j_h}, i.e. span of derivatives of order <f of the truncated (T−β_l)^{B_h+j_h−1}. Divide by a nonzero scalar and change node to β_l^{-1}; this is the f-jet problem in dimension j_h via a fixed diagonal scaling. Induction proves the maximal residual rank; the actual nonzero minor persists under separation of the coalesced nodes. Cases f=0 or no extras are handled by first groups. Dominance of W_h brings this special nonzero minor to true local pure marks. j_h=0 or g=0 is trivial.

Finally Σ_h j_h f_h=p r by the target condition. Therefore the sum before positive parts is (P−p)r−(b+P)(r−c)=Mc−r(c+L). For c≥r, independent last directions plus actual individual quotient dimension L give rc+rL, the expected value.

## Sparse-divisibility corollary, including b<P

Take arbitrary p,d with P=p+d and P | p b. Put g0=gcd(P,b), t=P/g0 and B=b/g0. Then t|p. Choose g0 equal physical blocks each of width B and excess j=t; use p/t cyclic consecutive targets per source, including source. They exist because g0=P/t≥p/t. k=(p+1)B−t≥1, and each block receives exactly p/t copies of k full contributors. Thus all deficits coincide, proving expected dimension at the fixed rank for EVERY c. This allows b<P, widths B=1, and d linear in b for fixed a. It is not a contiguous all-rank band without certification of neighboring ranks, and not general AOP. For other partitions and target patterns the same exact sufficient rank test applies.

## Exact physical sparse regression

The program below uses the deterministic GF(251) helpers rr, ns, rng, tensor, dot, std from AOP-2-Arbitrary-d-Physical-Exact-Replay.md. JavaScript equivalent executed exactly: a=6,b=10,c=14,p=4,P=20,d=16,r=30, ten width-one j=2 blocks, source l targets l and l+1, three own marks in each. All 30 local physical quotient dimensions were 14. Pure span rank 30; quotient Jacobian rank 420 and affine rank 840, exactly expected at the perfect format. This uses genuine width-one transfer, outside old bidiagonal target minimum.

~~~python
a,b,c=6,10,14
z=rng(901)
def v(n): return [next(z) for _ in range(n)]
A,B=std(a),std(b)
data=[]
for l in range(b):
    for h in range(3):
        x=v(a); y=list(B[l]); w=v(c)
        y[(l+1)%b]=h
        data.append((x,y,w))
Q=ns([tensor(x,y) for x,y,w in data],a*b)
assert len(Q)==30
rows=[]
for x,y,w in data:
    U,piv=rr([[dot(t,e) for e in Q] for t in
              [tensor(v,y) for v in A]+[tensor(x,v) for v in B]],len(Q))
    assert len(piv)==14
    rows.extend(tensor(u,w) for u in U[:14])
assert len(rr(rows,c*len(Q))[1])==420
assert 420+len(data)*c==a*b*c
~~~

## Quantified limitation of direct-sum sign balancing

In the subabundant case g=r−c>0, an exact all-nonnegative deficit witness of this type uses no j=0 blocks, and every B_h/j_h≤r/g−1, since f_h≥k_h>0. Weighted averaging gives max_h(B_h/j_h)≥b/P. Hence a necessary condition for such a block-sign witness is that the interval [b/P,r/g−1] contain a rational of the form B_h/j_h with integer B_h≥1,1≤j_h≤p. At exact dimension balance rL=c(L+d), the upper endpoint is L/d, and its gap above b/P equals p(b+P)/(dP), which is O(1/b) at fixed p, d proportional to b. Many sparse central ranks therefore cannot be resolved by merely optimizing block target choices in this no-cross-block-coupling proof. This is a model-specific obstruction, not a generic secant defect or a constraint on H3's independent mixed-row/receiver constructions.