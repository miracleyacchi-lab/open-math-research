# Two binary factors: growing rectangular gap via literal two-sided Cauchy tangent transfer

2027-01-02 JST. New unconditional ordinary all-ranks family for vector dimensions (2,2,b,b+d), d>=2, b sufficiently large relative d^2, using actual first-order mixed split. Extends fixed gap2 proof; no numerical tensor rank or Lean. No literature-priority claim. Reference Abo–Ottaviani–Peterson arXiv:math/0607191 (square two-binary deficiency known); this proof derives rectangular rank independently.

## Theorem

Let integers d>=2,b>= (d+2)(3d+4) (conservative uniform bound). Over characteristic0 algebraically closed field, every secant variety of Segre P^1×P^1×P^(b-1)×P^(b+d-1) has expected dimension min(R(2b+d+1),4b(b+d))-1. In particular d may grow on order sqrt(b); not only fixed gap.

Affine tangent width S=2b+d+1, ambient N=4b(b+d). Identity
  N/S = 2b+d-1 - (d^2-1)/(2b+d+1).
Our bound gives strict 0<(d^2-1)/S<1, so upper critical R_+=2b+d-1, lower R_-=2b+d-2. Write R=2b+a+e, with a,e nonnegative differing by at most1 (or any satisfying bounds below), a+e=d-1 upper, d-2 lower. Split first binary factor into two literal coordinate slots L,R, population b+a and b+e. Core other binary A=K², B=K^b, C=K^{b+d}. Write W=A tensor B.

## 1. Actual core tangent rank and true raw kernel relations

For donor/source slot with ordinary b+a owners, choose q_i in W (i=1..b) and extra q_*^k (k=1..a)
  q_i=(1,t_i) tensor e_i,  q_*^k=(1,0) tensor v_k
with t_i distinct nonzero, v_k independent B vectors. Let P span all q, dim b+a (mod span q_i, extras independent). Let actual last vectors w_i,w_* independently span dimension b+a in C (possible since a<=d). Each T_{q} (actual affine two-factor tangent in W) has dimension b+1 and satisfies T_q+P=W: for ordinary row i, its tangent supplies both A directions on row i and slope t_i on every other B-row; q_j slope t_j distinct gives both on others. For extra star, tangent supplies slope0 on all rows, q_j slopes nonzero give other. Thus ordinary CORE tangent span in W tensor C equals
       P tensor C + W tensor C_0,
C_0=span of actual w, dim b+a. Actual rank (b+a)(c+2b-(b+a)) with c=b+d. Raw core tangent count (b+a)(b+c), so exact raw core kernel dimension (b+a)a. 

For each ordinary i, choose a relations indexed k. Let
  h_l^ik=t_i v_{k,l}/(t_l-t_i) for l!=i, h_i^ik=0.
Then q_*^k+sum_l h_l^ik q_l belongs to T_{q_i} (on row l!=i its A slope t_i exactly), and these a vectors are independent mod q_i due distinct extra q coefficients. Hence genuine raw relation: this actual A/B tangent replacement at owner i tensored w_i minus the indicated actual C replacements of extras/ordinary owners at last vector w_i. Its derivative under first binary movement of each owner by rate lambda_i or mu_k into opposite slot is
  (lambda_i-mu_k) q_*^k tensor w_i
       +sum_l (lambda_i-lambda_l) h_l^ik q_l tensor w_i.
(Overall sign immaterial, same literal owner rates in all columns.) There are a independent relation directions per source ordinary.

For extra owner k, T_{q_*^k} contains every q_*^h, and the vector sum_l (v_{k,l}/t_l)q_l (has A-second component v_k and arbitrary A-first). Mod own radial q_*^k these give a independent tangent directions (a-1 other extras + one ordinary combination). Their genuine raw relations similarly produce derivative columns
  (mu_k-mu_h) q_*^h tensor w_*^k (h!=k),
  sum_l (mu_k-lambda_l)(v_{k,l}/t_l)q_l tensor w_*^k.
All these raw relation bases across owners independent because distinct actual nonradial A/B tangent coefficient blocks; total (b+a)a equals exact core kernel. For a=0 trivial no relations. These are relations before any incoming opposite radial columns; if those add independently, full slot kernel is exactly core kernel.

## 2. Opposite quotient, combined incoming+cross columns

For directional rank witness choose OPPOSITE core owner products ordinary p_l=(1,epsilon t_l) tensor e_l (epsilon nonzero distinct scale, not1) and e extra p_*=(1,0) tensor v'_h with v'_h generic independent. Opposite core rank as above, quotient (W/P') tensor (C/C'_0) where P'=span opposite row marks dim b+e and C'_0 span opposite last marks dim b+e. Quotient row dimension b-e and last dimension d-e, call Y. Source incoming actual first-binary radial replacement columns are exactly q tensor w projected into this quotient (each source owner once). In augmented transfer test include these source radial columns TOGETHER with derivative images of source true core relations section1. If this entire set independent (lower), radial columns independent and actual cross derivative injective in residual quotient modulo them. If entire set spans opposite core quotient (upper), derivative surjects opposite residual coker modulo radial columns. 

First quotient W by opposite ordinary p_l only and scale row coordinate by 1/t_l. Actual q_l maps (1-epsilon)e_l, extra q_*^h maps -epsilon v_h (v_h coordinate vector). Opposite extra marks map generic e-plane span(-epsilon v'_h) in this b-dimensional quotient, to be further removed. Last source w projections y_i in Y may be prescribed coordinate group labels. Augmented columns for ordinary source i (radial plus a derivative):
 - radial coordinate e_i (nonzero scale).
 - family h=1..a, row l!=i coordinate
   v_{h,l} [(1-epsilon)(lambda_i-lambda_l)t_i/(t_l-t_i)
                       -epsilon(lambda_i-mu_h)].
   row i arbitrary extra term eliminated by radial e_i.
All times SAME actual y_i.
For extra source owner k, radial -epsilon v_k and a-1 extra-to-extra derivative columns (mu_k-mu_h)(-epsilon v_h), nonzero scales for distinct mu; together span literal v_1,...,v_a. Its last derivative ordinary-combination gives (1-epsilon) diag((mu_k-lambda_l)/t_l) v_k. Thus augmented extra column block of size a+1, all times SAME y_*^k.

## 3. Exact group rank lemma with shared labels

Partition b ordinary source indices into any K nonempty groups G (K<=b), assign at most one extra owner to each group (requires K>=a). Choose source last projections y_i as corresponding coordinate vector in Y when K=dim Y. For each group G of size g, let eta=0 or1 denote whether one extra owner k0 present. Claim BEFORE removing opposite extra row plane, group columns in K^b have exact maximum rank:
    min(b,(a+1)(g+eta)).
All relevant minors nonempty on common actual t,v,lambda,mu,epsilon parameter space. Proof:

Use ordinary radial columns e_i for i in G, restrict remaining columns to complementary rows l notin G. For THIS GROUP witness specialize lambda_i=1 for i in G, lambda_l=0 otherwise, mu_h distinct nonzero. Consider formal epsilon=0 after scaling extra radial / extra-to-extra derivative columns by their nonzero epsilon factors to v_h (and constant mu factors). This is only coefficient matrix specialization to show a polynomial/rational minor nonzero at some finite epsilon!=0; no assertion actual target rank at epsilon=0. Ordinary derivative restricted family h has columns v_{h,l} t_i/(t_l-t_i), i in G. If eta1 add v_h times constant1 in each h-family, and in family h=k0 add v_{k0,l}*mu_k0/t_l. These functions (per family) are rational Cauchy functions with distinct poles t_i (nonzero), optionally constant1, optionally pole0; every selected subset evaluated at equal number distinct t_l outside G is nonsingular. Indeed multiply a nonzero linear combination by product of its chosen distinct pole denominators; numerator degree <=#functions-1 (with or without constant) and cannot have that many distinct roots. Linear independence follows residues and constant. Nonzero row/column scales t_i,mu harmless.

To realize maximal complementary rank choose needed number of columns across families, total min(b-g, a*g+eta*(a+1)); partition that many distinct complement rows among families matching counts. Specialize v_{h,l}=1 on its own chosen row subset and0 on other chosen subsets. Then selected minor block diagonal of nonsingular rational evaluation matrices. Thus complementary max rank attained. Add g radial pivots. This proves claim for one group as nonempty rank-open, which can intersect v independence, source t distinct, mu distinct, all OTHER group opens: each may use different v/λ sparse specialization, all polynomial/rational nonempty on same irreducible parameter product. Epsilon actual nonzero can be common by nonzero minors. If a=0 no derivative family, eta=0, group rank g trivially. 

Opposite extra row plane generic span(v'_h) dimension e independent from source group variables. For each group project to quotient of dimension b-e, maximal rank becomes min(b-e,(a+1)(g+eta)): generic quotient of fixed finite rank column span loses only required dimensions; choose generic e-plane simultaneously on finite nonempty open conditions for all groups. This e-plane is ACTUAL opposite extra pure row marks (1,0) tensor v'_h, not abstract projection of physical axes. Their true core tangent rank as Section1 because ordinary opposite slopes epsilon*t_i nonzero distinct. 

Now K=dim Y=d-e. Choose target last marks independently spanning C'_0 dim b+e, and source projections y by groups as above. Source last vectors can be chosen linearly independent while maintaining these projections: their projected rank K (all groups nonempty), nullity (b+a)-K <= b+e for K=d-e in stated lower/upper (equals b-2 lower, b-1 upper), choose independent lifts of nullity into C'_0. More formally the map from source coefficient space to Y fixed surjective and extend on kernel injectively into C'_0. Thus no fictitious independence of too many last vectors, source actual core rank formula valid in witness. Distinct group last coordinate directions literal direct sum. Overall augmented incoming+cross rank equals sum over groups min(b-e,(a+1)(g+eta)) at some actual tuple/rates.

## 4. Upper critical: full augmented rank in BOTH directions

For a+e=d-1, dim Y=d-e=a+1=K. We need group count g+eta>=ceil((b-e)/(a+1)) so each spans full target row quotient. Let q=ceil((b-e)/K). Then K q <= b-e+a <= b+a=source count. Partition total source b+a owners into K groups each size >=q, at most one extra per group (a=K-1). All groups have ordinary members in our bound b>>a; e.g. place one extra in a groups then fill each to q with ordinary, q>=2, use remaining ordinary arbitrarily. Thus augmented rank full in actual target core quotient. Repeat symmetric direction a,e exchanged. These rank properties are each nonempty Zariski opens in SAME unrestricted original two-slot core tuples and two physical motion arrays; although the directional witness uses opposite stars and slopes special, rank property intrinsic (core quotient computed on constant rank chart). Intersect both opens. 

At final tuple each central slot ordinary core span has exact rank as above; incoming radials may or may not independent, but derivative of CORE kernel is a subspace of derivative of true full split kernel. The augmented full-span condition gives induced true derivative onto each actual split slot coker (mod core+incoming), from opposite core kernel, independent literal split motion directions. Thus derivative from actual full split kernel surjects global coker (direct slots, true derivative from core kernel only opposite slot). Elementary pivot/Schur on actual full tangent matrix J(tau) gives full ambient rank for finite nonzero tau. No claim central core alone spans, and no arbitrary change of same owner rate. This proves upper.

## 5. Lower critical: independent augmented columns in BOTH directions

For a+e=d-2, K=dim Y=a+2. Partition ordinary b indices as evenly as possible into K nonempty groups, g<=ceil(b/K), place a extras in distinct groups (at most one each). Maximum group augmented columns (a+1)(ceil(b/(a+2))+1)<=b-e provided
   b >= (a+2)(2(a+1)+e).
Our conservative b bound ensures this AND swapped condition: a,e<=d, RHS<=(d+2)(3d+2). Thus each group augmented columns independent after opposite extra quotient, hence whole source incoming+core-derivative augmented list independent. Repeat other direction as above. 

Incoming source radial columns independent modulo opposite core, so true full split slot kernel consists EXACTLY core relations (no extra relations with incoming radials), as dimension count or restriction to radial coefficients. Actual derivative cross images from these core relations independent modulo opposite split image by augmented independence, so induced global kernel→coker map injective (opposite direct slots, arrays independent). Schur with actual tangent matrix finite nonzero split parameter yields independent all raw ordinary tangent columns at lower R. 

Both critical exact. Subset/appending actual owner tangent blocks gives all ranks, Terracini. No claim beyond stated growing gap threshold or for square d=0 defect. No finite-field/tensor sweep or formal Lean.
