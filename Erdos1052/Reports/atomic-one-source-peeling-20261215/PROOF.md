# Atomic-denominator peeling and effective one-source bound (2026-12-15 JST)

Paper-level continuation of effective-protected-peeling-20261215. Main improvement: an explicit all-dyadic bound on a in terms of ONLY binary critical count M2, independent of e and M5; a much better odd-source exponent bound exp(O(M5 log M5)); characterization of the previously unprotected binary prefix equality by a single Fermat-prime subtree and a smaller-or-equal actual single-five UPN. No unconditional M2 bound, no Lean/kernel or official submission. Earlier ESS arguments already gave ineffective X(M2); this report supplies an effective replacement. No exhaustive originality claim.

## 1. Setting

Let n be an actual single-five unitary perfect integer n=2^a 5^e prod_{p in P} p, a,e>=1, P distinct odd primes outside 5. Then

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.

Each ordinary prime has a unique supplier with multiplicity one, and every ordinary edge p->q, q|(p+1), decreases. Hence disjoint complete forests are owned by the two source numerators. An ordinary row is p+1=U_p prod children, U_p=2^h 5^w, h>=1,w>=0. For a complete forest with root product R and smooth product D, R F=D, F=prod(1+1/p)<2. Its critical count M is the count of leaves, branches, and unary rows with U!=2. M2 and M5 denote the two counts. Let X be direct binary five-charge plus total binary row five-charge, Y the sum of h on five forest. Exact cancellation yields

    2^Y<5^X<2^(Y+1), Y=floor(X log_2 5), X>=1, Y<=a.

In fact five group abundance is 2^(Y+1)/5^X, and binary group abundance is 5^X/2^Y, both strictly between 1 and 2.

## 2. Normalize compressed nodes, not expanded monomials

Compress maximal pure unary multiplier-two stretches. Each compressed vertex v represents a base critical row with multiplier U_v and ell_v>=0 pure unary ancestors; its actual top label and full smooth product satisfy

    P_v=1-2^(ell_v+1)+2^ell_v U_v prod P_child,
    D_v=2^ell_v U_v prod D_child.

Put f_v=P_v/D_v. Then

    f_v=prod f_child - 1/d_v^- + 1/d_v^+,
    d_v^+=D_v, d_v^-=D_v/2^(ell_v+1)=(U_v/2)prod D_child.

Each of the 2M signed corrections is an atom with its own positive integer 2,5-smooth denominator. Retain identities even when denominators coincide. The product f over compressed roots is R/D. Sort atoms by nondecreasing denominator with ties placing descendants before ancestors. At a single vertex d^-<d^+, so its negative atom always precedes its positive atom. Every descendant's atoms precede the ancestor's negative atom, since d^-_v >= D_child. This ordering is crucial.

Let f_k (0<=k<=m=2M) be the result of using precisely the first k atoms, replacing the others by zero in the recursive formula, and taking the forest product. Thus f_0=1, f_m=R/D.

### Positivity, height, and Lipschitz estimate

At a partially restored node, the normalized value is a product of child values minus c, where c is one of 0,1/d^-,1/d^- -1/d^+, each nonnegative. By induction every normalized value is <=1. To see strict positivity, its unnormalized value is an integer of the form

    2^ell U prod Ptilde_child - r,
    r in {0,2^(ell+1),2^(ell+1)-1}.

For a leaf U>=4 (the actual prime is >=3). Its value is at least 2. For a nonleaf, every child value is >=2 by induction, U>=2, so again the value is at least 2. Thus 0<f_k<=1 for every k. This also holds for any state with its negative atom restored before its positive atom, even without the prescribed intervertex ordering.

Each monomial in the recursive expansion chooses atoms at an antichain of vertices, at most one per vertex. Its denominator divides D because the corresponding subtree smooth products are disjoint and each atom divides its subtree product. Therefore D f_k is an integer and, for S_k=sum_{i<=k} ln d_i (S_0=0), the denominator of f_k divides prod_{i<=k} d_i. The logarithmic height of G f_k is at most ln G+S_k for any integer G>=1.

Changing one atom of denominator d changes its own subtree normalized value by 1/d in absolute value. At each ancestor, and in the forest product, this is multiplied by the product of unchanged siblings, all in (0,1]. Hence |f_{k+1}-f_k|<=1/d_(k+1) and

    |f_m-f_k| <= (m-k)/d_(k+1) <= m/d_(k+1) (k<m).  (A)

This estimate requires no expansion into 3^M terms.

## 3. Effective atomic peeling, including the unprotected alternative

Assume beta in {2,5}, E>=1, G positive integer, A0=S D with S a 2,5-smooth integer, A=G A0, and

    beta^E+1=A f_m,  beta^E+1<=A<3 beta^E.        (B)

G need not be smooth. Take C=10^12, L=1+ln(4E+4), V=1+ln G and Z=V+ln(6m)+1 for M>=1. We prove: either A f_k=beta^E for some k, or

    E < [2 Z (12 C (2M+1))^(2M+1)]^(4/3).        (C)

If every A f_k is divisible by g>1 coprime to beta, the equality alternative is impossible, and (C) holds.

Proof: for each nonzero Lambda_k=A f_k/beta^E-1 apply the degree-one rational form of Matveev's theorem to at most three positive rational bases 2,5,G f_k. Exponents in A0/beta^E are bounded by 4E+4 since A0<=A<3 beta^E. Their height parameters can be 1,2,V+S_k, since 0<f_k<=1 and h(G f_k)<=ln G+S_k. If only one nontrivial base remains the rational denominator bound suffices, or apply the t=1 form. The numerical constant 1.4*30^6*3^4.5*2 is less than C. Thus

    |Lambda_k| > exp(-CL(V+S_k)).                 (D)

By (A),(B), for k<m,

    |Lambda_k| <= beta^(-E)+3m/d_(k+1),

with |Lambda_m|=beta^(-E). Stop if E ln beta<=CL(V+S_k)+ln 2. Otherwise the two bounds force

    ln d_(k+1)<ln(6m)+CL(V+S_k).

Set z_k=Z+S_k. On continuing, z_(k+1)<=(CL+2)z_k<=3CL z_k. At k=m the full Lambda_m is nonzero and forces stopping. Provided no zero Lambda occurred, at stopping E ln beta<=2CL z_k< Z(3CL)^(m+1). Since ln beta>1/2 and L<4+ln E,

    E < 2Z [3C(4+ln E)]^(m+1).

With r=m+1 and t=ln E>=0, 4+t<=4r exp(t/(4r)), proving (C). All partial values were positive without treating zero or negative prefixes separately.

For integer G<=3 and M>=1 use Z=2+ln G+ln(12M)<6+M. Define

    B(M)=[(12+2M)(12*10^12*(2M+1))^(2M+1)]^2.

Since the bracket exceeds 1, (C) implies E<B(M). This is increasing in positive integer M. For M=0 the forest product is 1; where needed handle the empty forest explicitly rather than dividing by m=0.

## 4. Odd-source consequence: sharpened effective e bound

For the full five source, A=2D5, G=1, S=2 since v2(5^e+1)=1. Thus A f_k is an even integer, cannot equal odd 5^e. Also A=(5^e+1)F<3*5^e. M5>=1 because (5^e+1)/2>1. Since Z<4+M5 we obtain

    e < E5star(M5)
      =[(8+2M5)(12*10^12*(2M5+1))^(2M5+1)]^2.    (E)

The logarithm of E5star is O(M5 ln(M5+1)), versus the earlier log-bound of order M5*3^M5. This is independent of M2,a,X, all depths/individual charges, and does not assume 8 does not divide e.

A quantitative necessary complexity lower bound follows: for M5>=1, ln E5star<=8 M5 ln(36*10^12 M5). For e>=2 consider M5>=ln e separately, and otherwise replace ln(36*10^12 M5) by ln(36*10^12 ln e). In either case

    M5 > ln e / [8 ln(36*10^12 ln e)].

This is a NECESSARY lower bound on complexity, not the needed upper bound. Since M5<=2 L5+K5, it strengthens the R2 complexity-growth obstruction.

## 5. Binary prefix equality forces one Fermat subtree

Use full binary source, G=1, S=5^c where c=v5(2^a+1), A=5^c D2. If M2=0 then 2^a+1=5^c. Necessarily a=2: a=1 impossible, and a>=3 forces c even mod8, then (5^(c/2)-1)(5^(c/2)+1)=2^a forces both even factors to be powers of two differing by two, hence 2 and 4, impossible. Assume M2>=1.

Case I: no prefix equality A f_k=2^a. By (C), a<B(M2).

Case II: equality at k. Since A f_k=5^c prod root Ptilde, and all Ptilde are positive integers >=2, every root Ptilde is a pure power of 2 and c=0. Descend through untouched nodes (neither atom restored): Ptilde=2^ell U prod Ptilde_child forces U to be a pure 2-power and each child value to be a pure 2-power. A fully restored node cannot be reached on this descent: by descendant-first order all its children are actual, and Ptilde=P_v is an odd prime >=3.

The reached frontier thus consists of nodes with only negative atom restored. By ordering, all their descendants are fully restored. The corresponding partial unnormalized value is 2^ell(p_base-1), where p_base is the actual critical-row prime under the compressed stretch (not its top label). Hence p_base=2^j+1. Primality forces j to be a power of two, and p_base!=5. For j=1 p_base=3 and its subtree contains 3; for j>=4, j-1 is odd, so p_base+1=2(2^(j-1)+1) supplies the ordinary prime 3 as a child. All frontier subtrees are disjoint; unique supply of prime 3 forces at most one such node. There must be at least one because a nonempty finite tree descends from untouched nodes to a restored frontier (untouched leaves could occur as well; these contribute only pure smooth multipliers). More directly X>=1, c=0, and every reached untouched node has no five-charge; therefore at least one partially restored node is needed to conceal any positive charge. Thus there is exactly one, and its base subtree contains ALL binary five-charge X (pure stretched ancestors contribute none). The case p_base=3 is impossible because its row 3+1=4 and it has no descendants. Thus j>=4.

### 5a. Effective Fermat-subtree cap

The base row has h=1, one child 3 with no descendants, and

    2^(j-1)+1=(p_base+1)/2
              =3*5^w prod_{q other child} q.

The other child forest has critical count M'<=M2. If empty, equality 2^(j-1)+1=3*5^w contradicts mod4. Otherwise normalize with G=3, S=5^w, beta=2, E=j-1. Its smooth product A=3*5^w D_other is full numerator times F_other<3*2^(j-1). Every A f_k divisible by 3. Apply protected (C): j-1<B(M')<=B(M2), so j<=B(M2).

The complete base subtree smooth product D_base is 5^X times a power of 2. By telescoping D_base=(2^j+1)F_base<2(2^j+1)<2^(j+2). Therefore X<j+2<=B(M2)+2. In Case I the same bound on X follows directly from 2^Y<5^X<2^(Y+1), Y<=a<B(M2).

### 5b. Actual smaller-or-equal solution with the SAME e (additional deduction)

For the prefix equality case, let H_base be the dyadic mass of the complete base subtree, and H_out that of every binary row outside it (including the ell stretched rows). The product of untouched multipliers outside the subtree is exactly 2^H_out, and the partial value of the base row is 2^j. Hence A f_k=2^(H_out+j)=2^a. Since H_base+H_out=a-Y we get H_base=j-Y.

Replace the entire binary source by exponent j and keep precisely the complete base subtree and the unchanged five-side forest. They are disjoint; the binary numerator is p_base=2^j+1. Their ordinary prime multiplicities and valuations still match exactly: binary supplies X and dyadic mass j-Y, five supplies e-X and dyadic mass Y, with its direct dyadic factor 2. Their product is an actual single-five UPN n'=2^j 5^e prod_(retained ordinary) p. Moreover j<=a, n' divides n, and j<a if any binary row was dropped. This is not a new numerical UPN and the smaller solution need not obey all H2's filters on a. No assertion that such Fermat-base solutions do not exist beyond the tested range.

An odd e has the prime 3 in the five source, so the equality alternative is impossible in that case (in fact the previous fixed dyadic-layer route also handled odd e). The characterization and bound do not need e odd.

## 6. Full all-dyadic a cap with ONLY M2

Write M=max(1,M2), N=3^M, J=B(M)+2. Sections 5-5a give X<J, also when M2=0 (a=2,c=X=1). We recall and reproduce the earlier elementary estimates explicitly with X replacing e.

Each compressed subtree has at most 3^critical_count signed smooth terms, all dividing its full smooth product, by the recurrence P_v=1-2^(ell+1)+2^ell U prod P_child. Forest products preserve the bound. Each binary-source quotient has an expansion with at most N signed terms +/- 2^k 5^w, w<=X, since its ordinary forest is a disjoint subforest.

Let t=v2(a), b=2^t, u=a/b odd. The quotient Q=(2^(bu)+1)/(2^b+1)=1+sum_{i=1..(u-1)/2}(2^(2bi)-2^((2i-1)b)) has at least u-1 transitions in its ordinary binary expansion padded by zeros. But each smooth term with w<=X has at most 3X+1 binary bits, and adding/subtracting one power of two changes at most two transitions (order positive terms before negatives). Thus

    u <= 1+2N(3X+1).                             (F)

For t>=2 the Fermat base 2^(2^t)+1 divides binary source, is 5-free, and is 2 modulo3. Some ordinary root p=2 modulo3 therefore supplies the unique child 3. Since ord_p(2)=2^(t+1), p=1 mod2^(t+1), h_p=1. Separating child 3 before compression, D0=(p+1)/2=3*5^w prod other child labels is 1 modulo 2^t. Expand D0=sum_{i=1..s} c_i 2^k_i, s<=N, sorted k_i>=0, 3|c_i, |c_i|<=3*5^X. Every prefix -1+sum_{i<=l} c_i 2^k_i is nonzero modulo3, and divisible by 2^min(t,k_(l+1)) when l<s. As D0 is odd, k_1=0. Put Hx=ceil(log2(1+3N 5^X)). Magnitudes of these prefixes are <=2^(Hx+k_l). By induction either next k reaches t and t<=l Hx, or k_(l+1)<=Hx+k_l. At the final nonzero prefix use its divisibility by 2^t. Thus

    t<=N Hx <= N H, H=3J+ceil(log2(1+3N)).

This also holds trivially for t=0,1. Combining with (F),

    a <= Astar(M2) = 2^(N H) [1+2N(3J+1)].        (G)

This is an explicit, effective upper bound independent of M5 and e. Combined with Y<=a and M5<=Y, (E) also bounds e in terms of M2 alone, e<E5star(Astar(M2)). Accordingly all solutions with a specified upper bound on M2 form a finite effectively enumerable set: a,e bounded; each ordinary row is in the unique descending closure of their two numerators, whose prime factors are determined, hence n determined or impossible by balance. This is not unconditional finiteness.

## 7. Proven versus open; references

No proof of an unconditional bound on M2, its binary leaves or its internal exceptions. Official R2 still needs upper bounds; (G) eliminates the need to bound FIVE-source critical counts independently if binary counts can be bounded. Earlier source-local-sunit-fermat-20261214 and local-charge-dominant-antichain-20261215 used ineffective ESS height constants for X(M2); previous effective-protected-peeling-20261215 handled protected expanded terms and required both M2 and M5 for all-layer explicit a. The new steps are atomic rather than expanded-term peeling, positivity/Lipschitz, ordered zero-prefix characterization, effective Fermat-subtree handling, and combining them with the earlier elementary estimates. Targeted prior-report comparison only, no global priority claim.

- Official H2 exact definition read 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; all its four R1/R2 children listed open at retrieval. The theorem here applies even without its congruence filters.
- Matveev rational-field bound: E. M. Matveev, Izv. Math. 64 (2000), DOI https://doi.org/10.1070/IM2000v064n06ABEH000314 ; explicit Theorem 3 in https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf .
- Graham, Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), https://www.fq.math.ca/Scanned/27-4/graham.pdf (different squarefree odd-part regime).
- Previous proof: https://github.com/miracleyacchi-lab/open-math-research/blob/4c448fbd00edc18bc255257654a5a15b6c2ae4eb/Erdos1052/Reports/effective-protected-peeling-20261215/PROOF.md .

Arithmetic regressions verify atom ordering, positivity, denominator divisibility and heights, Lipschitz tails, pure-two prefix classification and outside-dyadic-mass identity on synthetic equality controls, plus known exact source balances. Synthetic profiles are not actual UPNs or numerical evidence of one. No computational cutoff enters universal statements. No Lean proof or official closure.

Verification: two complete deterministic Python runs matched byte for byte. 11,576 synthetic atomic prefix states, of which 43 were power-of-two prefix controls; 24 known source prefix states over 3 exact known balances; 5,000 constant/complexity estimates. These are regression checks, not the proof of the universal statements.
