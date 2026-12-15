# G54 — simultaneous genuine derivative circulation inside third-axis blocks

## Target and notation
Work over complex numbers, with 4 ≤ a ≤ b < c < (a−1)(b−1) and c > L = a+b−2. Set R = ceil(abc/(L+c)), E = ab−R. Use balanced first-axis source sizes M_h in {floor(R/a),ceil(R/a)}, quotient sizes K_h=b−M_h, K_*=min K_h, and f(t)=t(L−t+1). We prove full rank abc of the span of R genuine affine Segre tangents under the exact conditions below. No added assumption on surplus RL−cE is used by the proof. The names “source” and “lane” refer to first-axis basis vectors and third-axis basis vectors respectively.

## Theorem A (finite block circulation criterion)
Partition the c third-axis lanes into directed cycles, including possible singletons. Give lane l an integer t_l≥2 on non-singleton cycles and t_l≥1 on singletons, with sum t_l=R, and T=max t_l≥2. Require each cycle to have at most a owner slots in total, and K_*≥2T−1. Give each non-singleton outgoing edge l→l' an integer x_l≥0; set incoming and outgoing values to zero for a singleton. For every lane l require
  x_prev ≥ max(0,E−f(t_l)),
  x_l ≤ t_l L−E+x_prev.
For every non-singleton edge require x_l ≤ t_l (K_*−t_l'). Then the full tangent rank is abc. Singletons may instead be checked just by f(t_l)≥E, which implies their two inequalities.

### Schedule and available rows
List the owner slots block by block and assign successive first-axis labels cyclically modulo a. This makes all sources in each block distinct and all source sizes balanced. Write i for the owner index within a source h, y_hi for its second factor, and W_h=span_i y_hi. On the nonempty open where dim W_h=M_h, write V_g=C^b/W_g and P_g for the quotient. For each owner in lane l put z_hi=e_l+ε α_hi e_l' (singleton: e_l), where α values within each lane are distinct. Its first factor is e_h+λ v_hi. At λ=0 the Z-arms give RC independent rows spanning ⊕_g e_g⊗W_g⊗C^c. The following quotient rows are limits of genuine, λ-dependent linear combinations of tangent rows:
  B-arm at h,i: V_h⊗z_hi;
  ordinary A-arm into g≠h: P_g y_hi⊗z_hi in g;
  derivative with j≠i from h: ( ⊕_g (v_hj,g−v_hi,g) P_g y_hj ) ⊗z_hi.
The derivative is the Z-arm with direction z_hi at (h,j), minus the B-arm with direction y_hj at (h,i), divided by λ before taking the limit. Subtracting matching components or dividing perturbation parameters below changes neither the span at nonzero parameters nor the legitimacy of a nonzero limiting minor.

Let H_l be the t_l active sources of lane l and D_l=Σ_{h∈H_l}(M_h−1). Initially retain its B-arms and its ordinary rows into inactive axes. At ε=0 these fill Σ_{g∈H_l}K_g + t_l(a−t_l) dimensions. Under the generic second factors, the remaining need is I_l = Σ_{g∉H_l}(K_g−t_l). Adding all D_l derivative labels to the initial count gives f(t_l), so D_l−I_l=f(t_l)−E. No independence of all derivative rows has yet been assumed.

### True exports and simultaneous assignment
Prescribe x_l outgoing rows. The successor is inactive on every g∈H_l and offers capacity K_g−t_l' there after its ordinary rows. First use up to t_l(t_l−1) cross rows, at most t_l−1 into each g, as furnished by ordinary A-arms from h∈H_l distinct from g. The bound K_*≥2T−1 permits all of these per-axis capacities. To export one, subtract the B-arm at the unique owner of g in lane l, with second factor direction y_hi, and divide by ε. In the quotient the result is exactly (α_hi−α_gi_g)P_g y_hi⊗e_l', supported on g. For surplus x_l−t_l(t_l−1)>0 use derivatives (h,j) with h≠g, specializing v_hj−v_hi=e_g. The same B-arm subtraction with direction y_hj gives (α_hi−α_gi_g)P_g y_hj⊗e_l'. These derivatives are taken from distinct labels and are not used to fill lane l.

An assignment of the surplus derivatives to recipient axes g∈H_l exists. Each outgoing axis has residual cap u_g=K_g−t_l'−(t_l−1) after all ordinary exports. The total cap bounds the surplus by the edge inequality. One derivative source h has M_h−1 labels, and all edges h→g except the diagonal are allowed. Since c>L implies R>ab/2, min_h M_h ≥ max_g K_g−1. For t_l≥2, the combined label cap of sources other than g is at least (t_l−1)(max K−2)≥u_g. At least two targets see all sources, so checking these singleton cuts and the total cap proves the assertion by integral max flow. Non-singleton t_l≥2 is used in this matching argument.

The total surplus is no more than D_l−I_l+x_prev=f(t_l)−E+x_prev, by x_l≤t_l L−E+x_prev. That quantity is nonnegative even when exports are exclusively ordinary. The incoming rows fit in the inactive gaps, so x_prev≤I_l. Assign I_l−x_prev residual units to any of the unspent local labels (h,j) and specialize the corresponding v_hj−v_hi=e_g for their target inactive g. Within a block every source has just one centre i; set its v_hi=0, and every prescribed difference can be set independently. For every inactive g at ε=0 the second factors of retained ordinary rows, incoming exports, and retained own derivatives arise from distinct labels outside source g. This is because predecessor sources and own sources are disjoint, and within a source outgoing ordinary uses the centre, while outgoing derivatives use distinct non-centre labels. Generic y gives full V_g (choose all original y on a full-spark moment curve, for example). Active axes already have full B-arms. Thus one block has a nonzero full-rank minor after specializing v.

The λ-limit quotient of every block is supported exactly in the third-axis space of that block for every ε and all Y,v, including unspecialized choices (all its z and all normalized derivative rows have this support). A full block minor is a nonempty Zariski open condition in the common Y,v,ε parameters: the separate block certificate was shown by using rational operations for ε≠0 and a full-rank limit as ε→0. Generic simultaneous parameters exist by irreducibility. Choose nonzero ε first. Include the independent Z-arms and lift to a nonzero original minor at some λ≠0. This gives full actual rank; in particular the proof is not a statement that independent local row budgets can be assigned freely across arbitrary graphs.

The lower bound on R is the dimension bound (one cone tangent has dimension L+c). For the official integer-grid bridge, an abc-minor of the original tangent matrix is a nonzero integer polynomial of total degree at most 2abc in the factor coordinates. Iterated univariate interpolation gives an integer witness in the box {0,...,2abc} for each coordinate; further per-coordinate or formal Lean bridges are not asserted here.

## Theorem B (explicit leading negative band)
Let n=floor(R/c)≥2, r=R−nc, and Y=E−nL>0. Let k≥1 be an integer with c−r≤kr. Assume:
  a ≥ (k+1)n+1 ; (k+1)Y≤L ; K_*≥2n+1.
Also assume n(n−1)+kY≤(n+1)(K_*−n); if k≥2 assume n(n−1)+(k−1)Y≤n(K_*−n).
If c−r≥r, no additional condition is needed. If c−r<r, require E≤f(n+1) so that spare high lanes can be left as singletons.
Then H3 holds. In particular, the conditions are not bounded in the negative offset Y or the leading count n.

Proof. There are c−r low lanes of size n and r high lanes of size n+1. Pack them into blocks each with one high and j low, 1≤j≤k, and leftover high singletons only if necessary. In that cycle use x_0=n(n−1)+jY from high to low; decrease by Y at each successive low, ending with x_j=n(n−1) back to the high. Low inequalities hold with the stated recurrence, and the high budget is (j+1)Y≤L. The high incoming is ≥E−f(n+1)=Y−L+n(n+1) because Y≤L/2 and L≥4n from a≥2n+1,b≥a. Edge caps follow from the two bounds and the last-low edge n(n−1)≤n(K_*−n−1). Theorem A applies.

## An explicit simultaneous unbounded family
For n≥2, 2≤k≤n, v=k+1, choose integer Y with
  Y≥4n+1, (n+1−k)Y≥2n², kY>n(n+1).
Set a=vn+1, b=v(Y−n)+1, c=v(kY−vn+1).
Then L=vY, c divisible by v, R=a c/v, E=aY=nL+Y, r=c/v, c−r=kr, and K_*=Y. Indeed c+L=vb; substituting gives the exact critical R and balanced M_h=c/v. Strictness: a≤b, c>L because (k−1)Y>vn−1 (use Y≥4n+1 and (k−1)4≥k+1), and c−b=v[(k−1)Y−kn+1]−1>0. Finally (a−1)(b−1)−c=v[(vn−k)Y−vn²+vn−1]>0 since vn−k≥vn/2 and Y≥4n+1. The two edge inequalities are implied by (n+1−k)Y≥2n². This is genuinely negative relative to the f-layer since E>nL≥f(n) and f(n+1)−E=kY−n(n+1)>0. Some formats may also be covered by other methods; no archive-wide novelty claim.

## Theorem C (mixed proportions, and a sharp obstruction to distinct-slot block proofs)
For a non-singleton block with b_0 lanes, h high of size n+1 and b_0−h low of size n, suppose hL≥b_0Y and Y≤L−2n. Use a balanced cyclic word: lane i is high if floor(i h/b_0)−floor((i−1)h/b_0)=1. Let e_i=L−Y for high, −Y for low, and
  w_i = max_{0≤d<b_0} (−Σ_{j=1}^d e_{i+j}),  x_i=n(n−1)+w_i
with cyclic indices. Then w_{i−1}≥w_i−e_i: if the maximizing downstream interval would extend to all b_0 lanes on prepending i, its deficit is nonpositive by hL≥b_0Y. At a low lane w_{i−1}≥Y, so incoming fills its prescribed δ; a high lane already has δ≤n(n−1). Thus all circulation and incoming conditions of A follow. One can test exact x_i against the capacities, or use w_i≤L−1. Indeed every circular interval of d lanes contains at least floor(d h/b_0) high lanes by the floor-difference definition on the integer lift. Its deficit is at most dY−L floor(d h/b_0)<L. Therefore any partition into such mixed blocks with distinct-slot budget b_0 n+h≤a and the edge capacities of A gives another actual tangent construction. This permits rational mixtures other than one high per cycle, with no requirement of an exactly uniform count of lows per high. Singletons can be checked separately as in A.

An explicit sufficient consequence in the genuinely negative layer q=L−Y>n(n+1): put g=gcd(Y,q). Besides the strict format and n≥2, assume
  a≥E/g, K_*≥2n+1,
  n(n−1)+L−1≤(n+1)(K_*−n−1),
  n(n−1)+q−1≤n(K_*−n−1).
Then H3 holds, without an integral low-per-high ratio condition. Partition the lows into batches of q/g and at most one smaller positive tail, using Y/g highs per full batch and ceil((tail size)Y/q) for the tail. This uses at most r highs, because (c−r)Y≤rq follows from RL−cE≥0. Each batch satisfies the owner-slot cap E/g; remaining highs may be singleton since E<f(n+1). In a batch start carry z=0, use a high while z<Y (add q) and a low when z≥Y (subtract Y), until no lows remain. Budget ensures that one cannot run out of highs with lows remaining and carry z<Y. Any unused highs go to singleton blocks. Then 0≤z≤L−1, with z≤q−1 just after a low. Discard residual carry at the final low and close the cycle; the initial lane is high and f(n+1)>E. Assign x=n(n−1)+z on the edges. The donor and recipient inequalities of A follow by construction, and the two displayed bounds ensure the edge caps even into high lanes. No congruence restriction on c beyond the dimension requirements is imposed.

The distinct-slot method cannot itself close all H3, even with arbitrary mixed balanced blocks and no slot estimate beyond the actual sum. For n≥2,v≥3 choose arbitrarily large t with t≡1−2n (mod v), and take
  a=2n+1, b=(nv+1)t, L=b+2n−1,
  c=[v(n+1)−1]t−2n+1=v a t−L.
This is strict for t large: c−L=(v−2)t−4n+2 grows; the coefficient of t in (a−1)(b−1)−c is 2n(nv+1)−v(n+1)+1>0. Both L and c are divisible by v. The critical R equals (nv+1)c/v, since c+L=vat; E=(nv+1)L/v and Y=L/v. Thus exactly c/v of the lanes are high and RL−cE=0. The total of e over all lanes vanishes. In any partition satisfying A every cycle must itself have nonnegative sum of e, by adding its outgoing inequalities. Every cycle must therefore have zero sum of e; its fraction of high lanes must equal 1/v, so it needs at least v lanes and at least nv+1 owner slots, strictly more than a. This is an obstruction just to the balanced-size, block-wise distinct source construction, not to H3 nor to a method allowing repeated source labels. It remains even for arbitrarily large t; separately, many large-width points may already be known by other proofs. A universal treatment must allow overlaps or abandon these blocks.

## Limit
No unrestricted all-format claim. This requires block-wise distinct sources and per-edge capacities. G53's scalar transport always exists in its domain but there is no implication that a transport lies in this more geometric class. The unrestricted non-contained Gale branch, other negative formats, formal proof and official acceptance remain open.
