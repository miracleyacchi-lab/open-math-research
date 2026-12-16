# RECT-H3 audit 20 — tangent-first conormal elimination

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Fixed dependency: 406860f29b06ae98dba887dbedf753496ea0803d, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/{LOWER34.md,lower34.mjs}. Previous audit head: 68fcc8e7c7a8e0d36b020e6044f4914e826f58a9. Compare against main returned one intervening commit affecting only Erdos1052.

## Lemma
For X,Y of dimensions p,m, a target group has t fixed diagonal marks on distinct first and second coordinates and pm-G-t general unmarked products. Let K be their span. For an independent general source first factor x, the annihilator of K+x tensor Y has generic dimension z=max(0,G-m).
For a self group of width n=m, quotient dimension H=G, use the same products in source and target. At each unmarked product x_h tensor y_h the annihilator of K+x_h tensor Y+X tensor y_h has generic dimension z=max(0,H-p-n+2) if p,n>=2. For n=1 the tangent is the entire ambient space. All these conditions hold simultaneously.

Proof, distinct: quotient by x tensor Y is (X/<x>) tensor Y of dimension (p-1)m. The target marks have independent images because their second factors are distinct and none of their projected first factors vanish for general x. Projected general unmarked products extend the span to min(pm-G,(p-1)m), because rank-one products span the quotient. Each extension is a nonempty open rank condition. Subtraction gives z.

Proof, self: quotient by the chosen tangent is (X/<x_h>) tensor (Y/<y_h>), dimension (p-1)(n-1). The chosen product maps to zero. The projected s marks have rank min(s,(p-1)(n-1)): if s<min(p,n), specialize the quotient directions outside the marked coordinates. If s=p<n, choose x_h general so no marked first factor vanishes after projection, and choose y_h outside the marked second coordinates; then those second factors are independent. If s=n<p, interchange the factors. If s=p=n>=3, specialize both quotient directions to the sum of their coordinate vectors. In the quotient bases the first s-1 marks are independent diagonal tensors, and the last is the product of sums of the basis vectors and has a nonzero off-diagonal entry. For p=n=s=2 the quotient is one-dimensional and the marks span it. The remaining unmarked products are independent of the selected point and extend the span maximally by the rank-one spanning argument. Hence projected K has dimension min(pn-H-1,(p-1)(n-1)). Subtract to get z. For n=1 the claim is immediate. Finite intersections of the nonempty open rank conditions are nonempty on the same irreducible product parameter space. No independent copy of the self products is used. QED.

## Exact reduction
For source (n,H,s), N=pn-H-s. The original J-first chart of LOWER34 section 1 has dG unknowns, d=N-(p-k)(n-s). Alternatively restrict each coefficient to its product-tangent conormal first, with z unknowns per source point. This yields Nz unknowns. Let B_h be their ambient dual representatives in K^perp. Impose sum_h x_hi y_hu B_h=0 for exterior cells i>k,u>s. For private cells impose that this same sum annihilates the mark row and, when the target contains the mark, its column. These are exactly the original equations after product-equation elimination; the embedding of the quotient dual is injective. Either chart may be used. No claim of full rank follows from z>0 alone.

Corollary: self tests with H<=p+n-2 and distinct tests with G<=m are automatically injective. This is an unrestricted local lemma, not a complete H3 proof.

## Catalog classification
Reconstructed 2343 deduplicated pair systems from fixed plain, nested and blocks arrays; prior audit-19 criteria leave 761. Results:
category | count | z=0 | old dG total | new Nz total | min total | smaller
self | 200 | 18 | 57566 | 42601 | 36313 | 153
marked distinct | 433 | 0 | 118678 | 415394 | 114933 | 73
unmarked distinct | 128 | 0 | 19547 | 89828 | 19547 | 0
total | 761 | 18 | 195791 | 547823 | 170793 | 226

18 automatic self cases, all s=1, (p,k,n,H):
(13,6,3,14), (14,6,3,15), (21,5,3,22), (21,6,4,23), (22,5,3,23), (22,6,4,24), (23,5,3,24), (23,6,4,25), (24,5,3,25), (24,6,4,26), (4,4,3,5), (17,6,3,18), (18,6,3,19), (19,6,3,20), (20,6,3,21), (20,6,4,22), (22,6,3,23), (23,6,3,24).
Their old chart columns total 4122. Adding 18 disjoint cases to prior reported 1582 gives 1600/2343 under prior criteria; 743 remain (182 self, 433 marked distinct, 128 unmarked distinct). Prior proofs were not independently re-proved in this run.

Reproduce classification by using the catalog traversal and selfsplit/maxq functions in audit-19/classify.mjs at 70d429786615c9bb1b88f882c7bf78407f3e3e89. Replace its final for loop and console output with:
```js
const stats={}, auto=[];
for(const v of seen.values()){
 const [p,k,n,H,s,m,G,t,same]=v;
 if(same?selfsplit(p,k,n,H,s):G<=(m-t)*maxq(p,k,n,H,s,0,true)+t*maxq(p,k,n,H,s,1,true)) continue;
 const N=p*n-H-s,D=(N-(p-k)*(n-s))*G,z=Math.max(0,G-(same?p+n-2:m)),A=N*z;
 const label=same?'self':s?'marked':'unmarked';
 const x=stats[label]??={count:0,auto:0,old:0,new:0,chosen:0,smaller:0};
 x.count++;x.auto+=+(z===0);x.old+=D;x.new+=A;x.chosen+=Math.min(A,D);x.smaller+=+(A<D);
 if(z===0)auto.push(v);
}
console.log(JSON.stringify({all:seen.size,stats,auto},null,2));
```
The classification was executed on the fetched literal data; the assembled standalone local script has not separately been run on a local copy of lower34.mjs.

## Independent finite-field checks
All 18 zero-conormal cases plus 5 positive-dimensional examples checked with actual raw product and tangent matrices over F_1009 and a new NumPy random generator (seed 2026121704). All passed first attempt. Five positive examples (p,k,n,H,s,m,G,t,same; N,z,rank):
(13,6,3,15,1,3,15,1,1);23,1,23
(13,6,3,16,1,3,16,1,1);22,2,44
(14,6,3,15,1,3,15,1,0);26,12,312
(13,6,3,14,1,1,4,0,0);24,3,72
(13,5,1,2,0,3,18,1,0);11,15,165
These finite checks are not an unrestricted positive-conormal theorem. Nonzero minors lift via the original polynomial systems or clearing pivot denominators.

The official target remains 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), fixed integer grid {0,...,2abc}. Conditional on a full tangent minor, its degree is at most 2abc, and the grid follows by induction on variables and the univariate root bound. The present lemma does not alone prove full tangent rank.

No full H3 closure, no Lean work or official submission, no re-audit of every global dependency, no exhaustive novelty claim. Next: positive-conormal self cases (182), smaller marked-distinct charts (73), and global dependency closure.
References: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; Abo–Ottaviani–Peterson, doi:10.1090/S0002-9947-08-04725-9.
