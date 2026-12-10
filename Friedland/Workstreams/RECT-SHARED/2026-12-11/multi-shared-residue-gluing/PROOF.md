# Multiple shared labels: residue-complete rectangular strips (2026-12-11 JST)

Scope: RECT-SHARED, not the square H1/H2 workstream. Exact targets and pinned sources in TARGETS.json. Let r=ceil(abc/(a+b+c-2)). We prove the official bounded integer tangent-witness conclusion for H2 with a=3,b>=5,c=floor(3b/2), and H3 with a=4,c=2b+s, s=-1,0,1, b>=4 (b>=5 when s=1). These are infinite subfamilies, not solutions of either entire target. No novelty claim against the whole archive; no Lean verification/submission.

## Gluing lemma
Over C let A have dimension a, B=B0 direct sum Bi (1<=i<=g), C=C0 direct sum Ci. Write e=dim B0,d=dim C0,pi=dim Bi,qi=dim Ci. Use h common triples in A x B0 x C0 and ni private triples in A x (B0+Bi) x (C0+Ci). Count h+sum ni labels. Suppose:
D_i: the full three-arm tangent map of those h+ni triples onto A tensor (B0+Bi) tensor (C0+Ci) is generically onto.
X_ij: for distinct i,j, the sum of the two spaces
span{x_it tensor pr_Bi y_it} tensor Cj
and B_i tensor span{x_ju tensor pr_Cj z_ju},
with factors ordered A,B_i,C_j, is generically the whole A tensor B_i tensor C_j. Here the private labels t,u run through ni,nj respectively.
Then the whole tangent map is onto. Indeed a dual annihilator F vanishes on the shared strips and every diagonal private block by D_i. Its restriction to every cross block annihilates the two X_ij spaces, since all terms involving B0 or C0 have already vanished. Thus F=0. Simultaneity is justified: the parameter space of all supported triples is affine irreducible. Each D_i full-rank witness yields a nonzero polynomial minor pulled back by the surjective local projection, even though the common labels are shared. Each X_ij witness gives a nonzero polynomial minor via projection onto the specified private x and y or x and z coordinates, surjective since i!=j. The product of these finitely many nonzero polynomials is nonzero. Hence all conditions hold simultaneously. No independent choices of the common labels are assumed. In particular the lemma also allows heterogeneous private block sizes. If ni=alpha*pi=beta*qi for fixed nonnegative integers alpha+beta=a, X follows directly by splitting A into alpha- and beta-dimensional parts and choosing coordinate pairs.

## Exact ceiling
In homogeneous case let b=gp+e,c=gq+d,n=apq/(p+q) integral, g>=1. Set Q=p+q,D0=e+d+a-2,K=a*(p*p*d+q*q*e-p*q*(a-2)). Expansion gives
abc/(a+b+c-2)-gn = (g*K/Q+a*e*d)/(g*Q+D0).
If (h-1)*Q^2<=K<=h*Q^2 and
(h-1)*Q*(Q+D0)<K+a*e*d*Q<=h*Q*(Q+D0),
then h-1 is strictly below the expression and h weakly above it for all g>=1: after multiplying positive denominators the inequalities are affine in g, satisfied at g=1 and with the appropriate slope. Thus r=gn+h exactly.

## Certified residue profiles
For a=3,p=10,q=15,n=18, let b=10g+e, e=1,...,10,g>=1, d=floor(3e/2). Use the following (e,d,h):
[[1,1,1],[2,3,3],[3,4,5],[4,6,7],[5,7,9],[6,9,11],[7,10,12],[8,12,14],[9,13,16],[10,15,18]]
For a=4,p=3,q=6,n=8, use the following (e,d,h), grouped by s=d-2e=-1,0,1:
[[1,1,1],[2,3,4],[3,5,6]]
[[2,4,4],[3,6,7],[7,14,17]]
[[1,3,2],[2,5,5],[3,7,7]]
The middle group e=7 replaces failed e=1, covering b congruent to 1 mod 3 from b=10 onward. The two other residues start at b=5,6. For s=-1 and +1, e=1,2,3 covers b>=4 (discard b=4 for s=1, outside strict H3).
All 19 exact ceiling budgets were tested. D and X are witnessed by integer matrices of full row rank modulo 1009 and 1013. See check.py and verification.txt. Each nonzero modular minor is nonzero over C, so the gluing lemma applies for arbitrary g. Small remaining H2 b=5,...,10 and H3 s=0 b=4,7 are covered by direct full tangent witnesses. Note even one prime is sufficient for each certificate.

## Official integer bound
The original global tangent matrix has entries of degree at most 2 in the factor coordinates. A nonzero full-row minor thus has total degree <=2abc. A nonzero polynomial of degree <=m cannot vanish on the full product grid {0,...,m}^N (induct on N using the univariate root bound). Therefore one common choice of all factors in {0,...,2abc} makes the tangent map onto, exactly the official bounded-witness formulation. This fixes the witness before universally quantifying over T. This is a mathematical proof, not a Lean proof.

## Limits
a=4,c=2b+2 had failed e=1,2 local profiles; the naive near-critical c=3b-6 shared-corner supports tested with e=3,4,5,p=1,...,4 also had rank deficit 3p. These are failures of those support choices, not counterexamples to Friedland. General remainder regions require new constructions or mixing block types with exact rank budgets. Prior work is reused, not replaced. The publication is additive and does not change the square proof or official submissions.
