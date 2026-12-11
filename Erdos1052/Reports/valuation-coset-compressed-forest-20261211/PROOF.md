# Valuation-preserving torus descent and compressed-forest mass (2026-12-11 JST)

Status M/C/O: paper proof using an established unconditional gcd theorem, exact arithmetic regression, original H2 and official R2 children not solved. Ledger blob cf8c2045cb2be85975f9c9df36b09ffc7059eaad read through repeated-successor-rank; official parent and R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread. Public Erdős 1052 and Formal Conjectures open; individual Left to Solve pages inaccessible. No full archive/lease/priority audit.

Credit ../source-character-rank-20261211/PROOF.md for finite compressed polynomial templates and source-involving characters, ../monic-boundary-charge-20261208/PROOF.md for valuation-protected uncompressed marked trees and monic polynomial sources, ../sparse-trinomial-mass-20261211/PROOF.md for opposite-base pure arms, and ../local-packet-complexity-20261211/PROOF.md. The new contribution is elimination of *all* exceptional cosets meeting a noncancelling valuation pattern, applied to compressed blocks with arbitrary repeat counts and arbitrary own/cross charges. The uncompressed bounded-row special case overlaps the earlier marked-row theorem and is not counted as new.

## 1. Valuation-protected gcd lemma

Fix a finite rational prime set S, integers beta>1, ell prime with ell not dividing beta, beta supported on S, a nonzero F in Z[X_1,...,X_m], and monic P in Z[Z] with nonzero constant term prime to ell. For C>0 let z=beta^N, N positive, x_i positive rational S-units, h(x_i)<=CN, with P(z)F(x)!=0. Require the following noncancellation condition: for every tuple y in (overline(Q_ell)^*)^m having v_ell(y_i)=v_ell(x_i), F(y)!=0. For example it holds if one monomial of F uniquely minimizes coefficient valuation plus the exponent-weighted coordinate valuations. Then uniformly over these admissible tuples,
    N_gcd,S(F(x),P(beta^N)) = o(N).
Here N_gcd,S is the sum over p outside S of min(max(0,v_p(F)),max(0,v_p(P))) log p. The threshold is not asserted effective. The same proof works for rational coefficients with their fixed denominators.

Proof: apply Levin–Wang, Greatest common divisors of analytic functions and Nevanlinna theory on algebraic tori, J. reine angew. Math. 767 (2020), 77–107, Theorem 1.13(a), https://doi.org/10.1515/crelle-2019-0033 (publisher HTML theorem read). For coprime polynomials, outside a finite union of translates of proper algebraic subgroups, the non-S gcd log is less than any fixed epsilon times the maximum coordinate height. No unproved conjecture used.

Assume a countersequence with N tending to infinity and gcd log >= eta N. At each stage consider a connected torus translate T containing infinitely many admissible points. Initially the full torus. Choose an admissible rational S-unit point t0=(x0,z0) on T. Connected subtori of the split torus have integral saturated character lattices. Parametrize T by t0 times monomials in independent parameters Y_1,...,Y_d, with inverse given by monomials in ambient coordinates divided by t0 (choose an integral lattice basis). The parameters of all actual points are rational S-units of heights O(N); all bases, exponents and constants of this parametrization are fixed on T. If z constant, then N fixed, impossible. Otherwise, after an integral unimodular coordinate change, z=z0 Y_1^g with g>=1.

Every algebraic root alpha of P is an ell-adic unit: monicity gives integrality, and the product of roots is an ell-unit. The irreducible components over overline(Q_ell) of P(z0 Y_1^g)=0 are fibers Y_1=xi, where xi^g=alpha/z0. Each xi is an ell-unit, since z0=beta^N0 is. Set other parameters to 1. Every x_i becomes x_i0 times ell-adic units, hence retains its valuation. The noncancellation hypothesis at t0 gives F(x)!=0 there. Consequently F is not identically zero on ANY component of the restricted P(z)=0. They are coprime Laurent polynomials, hence coprime after clearing Laurent monomials and removing monomial factors. Such monomial factors at actual S-unit parameters do not affect the non-S gcd. If a polynomial is a nonzero constant the gcd is bounded; in dimension one the same follows from a Bezout identity, clearing fixed rational denominators.

Apply Theorem 1.13(a) in the parameter torus with epsilon sufficiently small compared with eta and the height constant. All countersequence points for sufficiently large N must lie in finitely many proper cosets. Split into connected components and choose one containing infinitely many; its monomial image is a translate of smaller dimension in T, admitting an actual rational point. Repeat the argument. Strict dimension descent reaches dimension zero, contradicting N tending to infinity. In particular it is not legitimate merely to discard source-involving cosets; the valuation-preserving point on every fiber is what excludes them.

## 2. Fixed compressed tree templates

In exact single-five balance E=(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, ordinary primes are supplied uniquely. In any complete descendant tree T, p+1=m_p prod(child), m_p=2^h 5^w even (h>=1). For a more general UPN, choose a fixed finite hub alphabet S containing 2 and all split-supply bases; nonhub odd prime-power components are supplied entirely by a single parent and their edges descend. The same identity holds with nonhub components and S-smooth even m_p. For disjoint complete trees of roots r_i dividing a source P0=beta^N+1 with product Q=prod r_i | P0, exact telescoping gives
    prod_{all rows} m_p = Q prod_{all rows}(1+1/p) <= 2 Q.
The global unitary abundance is 2. Thus all multipliers and products of multipliers across any block have log height O(N), with fixed beta. Likewise if Q divides a fixed polynomial P(beta^N), its log is O(N) as N grows.

Compress an ascending unary word (m_1,...,m_d) repeated t>=1 as y -> A y-B, A=prod m_i, B=1+m_d+...+m_d...m_2. Treat V=A^t as one new S-unit coordinate (not t and not A-1). For input numerator U, denominator D, its output is
    [V*((A-1)U-BD)+BD]/[(A-1)D].
Keep leaf rows m-1 and branching rows m prod U_i-prod D_i over prod D_i. The number of leaves/branching rows, compressed blocks and total word lengths defines cost K; repeats t and integer magnitudes are unrestricted. Every finite tree has a representation (singleton unary words permitted), and at fixed K only finitely many ordered symbolic shapes. A collection's cost is the sum. Every numerator and denominator is a fixed integer polynomial in individual multiplier and aggregate V coordinates. This construction is inherited from source-character-rank.

At ell=2 every coordinate (including V) is even. For ANY algebraic inputs with the same 2-adic valuations, all have positive valuation. Leaves give numerator -1 mod the maximal ideal, denominator 1. Branches have numerator -prod D_i and denominator prod D_i. For words, A,V have positive valuation and B=1 mod the maximal ideal, so output numerator BD is a unit and denominator (A-1)D is a unit. Induction gives numerator and denominator units at 2 on the entire preserved-valuation region. Their products are units for collections. Consequently the gcd lemma applies to the numerator with ell=2 for ANY fixed odd beta, monic P with odd constant, and fixed finite S. Actual root integer (or product) divides the evaluated numerator because evaluated denominator is a nonzero integer. If all roots outside S and Q|P(beta^N), log Q <= N_gcd,S(numerator,P(beta^N)). Therefore, for each fixed K and all eligible root collections of total compressed cost <=K,
    log Q=o(N) uniformly.
This does NOT assume the own or cross charge is o(N), and holds with arbitrarily large internal exponents, branching sizes within fixed template, and arbitrarily many repeated unary rows.

## 3. Applications to all e parities and primitive layers

For single-five UPN, true ordinary five-source roots have product (5^e+1)/2, since 5^e+1 is exactly 2 mod4. Hence along any e-divergent sequence their total compressed cost tends to infinity. If the number of true roots is bounded by R0, at least one has log root >=(e log5-log2)/R0, and its own minimum cost tends to infinity along a suitable selection of maximal roots. More directly for every fixed K and delta>0, no individual root of log root >=delta*e has cost <=K eventually. This is stronger than the earlier compressed-root result requiring e-X=o(e).

For a primitive prime-power layer Q=(5^(b q^j)+1)/(5^(b q^(j-1))+1), b a positive power of two (including 1), q odd prime and b q^j dividing e with odd cofactor, all ordinary roots are disjoint, and Q is odd with no factor5. Put N=b q^j; log Q >= (1-1/q) N log5-log2 >= (2/3)N log5-log2. Its full complete forest cannot have bounded total cost as N tends to infinity, uniformly in b,q,j, even if other forests arbitrary. In particular each fixed-cost collection in such a packet carries o(N) log mass. Both e parities and sibling 8|e covered. For a fixed odd beta and fixed hub alphabet the same argument applies to odd sources in general UPN, with the premise that the product of selected nonhub components divides the source. No universal uniformity for moving S or beta.

## 4. Binary-source companion at ell=5

In single-five E, take ell=5, beta=2, P(Z)=Z+1. Consider compressed templates in which every repeated-word block contains at least one multiplier divisible by5 and the final (true-root) multiplier is divisible by5. No condition on other uncompressed rows. Under valuation-preserving perturbations every input is 5-integral; in each repeated word A and V have positive valuation, so all denominators remain units by induction. If the true root is a leaf/branch with charged multiplier its numerator is minus the unit denominator modulo5. If it is the final row of a repeated block, m_d divisible by5 gives B=1 modulo5, so numerator BD is a unit. Thus the same lemma yields log Q=o(a) for every fixed-cost collection of such binary-root trees. For uncompressed bounded-size trees this overlaps the earlier monic-boundary-charge result; the repeated-word case is the extension.

A complete finite class follows: fix K, assume all ordinary binary true-root trees together have a compressed representation of cost <=K with the preceding 5-charge conditions. Their product Q=(2^a+1)/5^c, c=v5(2^a+1)<=1+log_5(a) by LTE for a>0. Hence log Q=a log2-O(log(a+1)). The gcd lemma rules out a-divergence, so a is bounded in this class. From the exact two-adic balance sum_{p in P} v2(p+1)=a, ordinary count <=a and distinct prime count <=a+2. Fixed prime-count finiteness is classical Subbarao–Warren (1966), Theorem 4, DOI 10.4153/CMB-1966-018-4. Therefore this entire structural class is finite, without any additional e bound, not merely a new bound assumed equivalent to the conjecture. The structural premises are not established universally; uncharged roots, blocks without 5-charge and growing template costs remain.

## 5. Verification and limitations

Local Python exact regression (two identical executions): 1000 random compressed templates, 14440 expanded rows, 4000 independent unit twists, all five known unitary perfect examples, 9 true ordinary roots with hub alphabet containing2 and repeated odd bases. The local script compared the expanded integer and compressed rational expression by exact cross multiplication and checked numerator/denominator local units after independent valuation-preserving twists. Independently, the following JavaScript BigInt implementation ran twice identically: {"templates":1000,"rows":14792,"twists":4000}. These are synthetic arithmetic controls, not a proof of the analytic lemma or UPN witnesses. Lean/Lake not available in local container, no kernel/axiom/official checker or submission. No universal upper bound on a/e/L/K, no registered node closed, no percentage claim. New small report only; no active Lean imports, large binaries or historical ledger overwrite. Actual checkout storage-guard script not run; single small text file checked against size budget. Full worldwide and historical novelty not claimed.

```js
function replay(){
  let seed=1052;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const mult=(ell,force=false)=>2n**BigInt(1+rnd(4))*5n**BigInt(force&&ell===5?1+rnd(3):rnd(4));
  const product=xs=>xs.reduce((a,b)=>a*b,1n);
  function make(d,l,root=false){
    if(!d||rnd(4)===0)return {tag:0,m:mult(l,root)};
    if(rnd(3)===0)return {tag:1,m:mult(l,root),children:Array.from({length:2+rnd(2)},()=>make(d-1,l))};
    let word=Array.from({length:1+rnd(4)},()=>mult(l));word[word.length-1]=mult(l,true);
    return {tag:2,word,t:1+rnd(4),child:make(d-1,l)};
  }
  function expand(T){
    if(T.tag===0)return [T.m-1n,1];
    if(T.tag===1){let children=T.children.map(expand);return [T.m*product(children.map(x=>x[0]))-1n,1+children.reduce((a,x)=>a+x[1],0)];}
    let [p,N]=expand(T.child);for(let i=0;i<T.t;i++)for(let m of T.word)p=m*p-1n;
    return [p,N+T.t*T.word.length];
  }
  function packed(T,l,twist){
    const unit=x=>{if(!twist)return x;let u=1+rnd(20);while(u%l===0)u++;return x*BigInt(u);};
    if(T.tag===0)return [unit(T.m)-1n,1n];
    if(T.tag===1){const ch=T.children.map(x=>packed(x,l,twist)),D=product(ch.map(x=>x[1]));return [unit(T.m)*product(ch.map(x=>x[0]))-D,D];}
    const [P,D]=packed(T.child,l,twist),V=unit(product(T.word)**BigInt(T.t));
    let A=1n,B=0n;for(let m of T.word){m=unit(m);A*=m;B=m*B+1n;}
    return [V*((A-1n)*P-B*D)+B*D,(A-1n)*D];
  }
  const assert=(v)=>{if(!v)throw new Error("assertion failed")};
  let templates=0,rows=0,twists=0;
  for(let l of [2,5])for(let i=0;i<500;i++){
    const T=make(3,l,true),[p,N]=expand(T),[P,D]=packed(T,l,false),b=BigInt(l);
    assert(P===p*D&&P%b!==0n&&D%b!==0n);
    templates++;rows+=N;
    for(let j=0;j<4;j++){const [V,W]=packed(T,l,true);assert(V%b!==0n&&W%b!==0n);twists++;}
  }
  return {templates,rows,twists};
}
console.log(replay());
```

Sources: https://doi.org/10.1515/crelle-2019-0033 (Theorem 1.13(a)); https://doi.org/10.4153/CMB-1966-018-4 (fixed-count finiteness); https://www.erdosproblems.com/1052 ; https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean .
