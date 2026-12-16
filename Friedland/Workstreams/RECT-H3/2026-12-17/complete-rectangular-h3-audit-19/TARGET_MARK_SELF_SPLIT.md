# Audit 19: target-mark anchors and correlated self-test splitting

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Pinned LOWER34.md and lower34.mjs: commit 406860f29b06ae98dba887dbedf753496ea0803d, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/. Catalog blob b9e152097085ec845fb25d348b1c62c8a8ae76d7. Prior analytic conditions: audit 17 (71338b97a265cbcc420bb9bfa9b4e09b2b6552da), audit 18 (cc12c365e0ecf5b8980f65be960155299433f504).

## Target-mark anchor
Use LOWER34 §1's full unreduced ordered equations. Let p>=k>=3, source (n,H,s), distinct target (m,G,t), N=pn-H-s, B=p-k, C=n-s. Split target into columns. For one target column let j=0 or 1 according as it is unmarked or contains mark v outside the source marks. Its quotient F has dimension q<=p-j, F e_v=0 if j=1. For q=0 no equations, q=1 generic radial equations suffice. Set d=q-1>0, A=p-1-j=dZ+ell, 0<=ell<d.

When j=1, private cell (v,u) for every ordinary source column u>s has full vector equation T_vu=0 in this target quotient, not just T_vu(F e_v)=0: the tangent of target mark v includes X tensor its target column. Choose one extra unmarked source product e_v tensor e_u per ordinary column. Every other source first factor lies in x_v=0. The full private equation isolates the extra product's covector and kills it; its radial equation may vanish identically. Remaining equations are the previous local model on p-1 active coordinates with k-1 active marked rows, hence B bottom coordinates and A=p-2. Thus audit 17/18 constructions work with C extra anchors. For N<C take a subset. For j=0 nothing changes. Injectivity of the unreduced equations is open; intersect with generic product-rank and raw-chart opens. For j=1 require s<k, automatic from disjoint mark indices.

For q>=2 either condition suffices:
* N <= C(B+j)+floor(C A/d) + (floor(s B/d) if d<=s else 0).
* M=max(0,N-C(B+j+Z)), h=min(s,d), v0=max(0,M-B); require h v0+(d-h)M<=C ell, (h=0 or v0<=C), (d=h or M<=C).

Marked-column capacity stays B, not B+j. Each passing q admits smaller dimensions by composing the quotient with a surjection and pulling back covectors. Choose column dimensions totaling G, at most respective maximum Q_j: G<=(m-t)Q_0+t Q_1 suffices. The target kernels contain their marks and have bases with p-q-j unmarked owners per column; total target products pm-G. Distinct source and target families permit intersecting the nonempty rank opens.

## Correlated self-test
For a self group (n,H,s), let j_u=1 for u<=s, 0 otherwise. Choose integers 0<=q_u<=p-j_u summing to H. Put N_u=p-q_u-j_u unmarked products in column u, using generic independent first factors, together with its mark if present. Their common annihilator is the direct sum of F_u quotients of dimensions q_u. Total unmarked count pn-H-s. Source and target use exactly the SAME products.

For each source product in column u its own F_u component vanishes by the self variation X tensor e_u, whose image fills F_u. In a DIFFERENT column w, source factors and target quotient F_w depend on disjoint owners. Radial and private equations on that component are exactly the local distinct-column equations; products in other source columns do not contaminate T_iu. Thus all components vanish provided for every ordered u!=w:
* q_w<=1 or N_u=0: automatic;
* j_u=1 otherwise: q_w=2 and N_u<=p-k (single marked source-column construction);
* j_u=0 otherwise: N_u<=p-k+j_w+floor((p-1-j_w)/(q_w-1)) (ordinary construction with target-mark anchor).

For each ordered pair source factors and target quotient range over independent parameters; every admissible quotient can be realized by its kernel owners. Intersect the pair rank opens and owner independence opens on the irreducible product of column owner spaces. Diagonal components vanish identically. Hence the unreduced self equations are injective at one valid shared-product configuration. This rank is open in the original unsplit family on its product-rank chart; intersect with generic raw-chart open. For n=1 there are no cross pairs. This is not an independent-copy witness. Implication uniform in all dimensions; search for q_u is finite per tuple.

## Catalog and checks
Exact classification of pinned literal catalog, deduplicated by (p,k,n,H,s,m,G,t,same), yields:
| category | count | reduced columns |
|---|---:|---:|
| prior |1184|67705|
| new unmarked distinct |110|15338|
| new marked distinct |96|23200|
| new self |192|2820|
| remaining unmarked distinct |128|19547|
| remaining marked distinct |433|118678|
| remaining self |200|57566|
Total 2343 / 304854 columns. Analytic coverage 1582 / 2343, 109063 reduced columns. Remaining 761 / 195791. Self recursion 14362 calls. Column permutation within mark status preserves conditions. Overlap with older numerical replay unknown.

Example distinct p=13,k=6,source (1,3,0),target (3,15,1): N=10, choose q=(5,5,5); full target-mark private equation makes the marked quotient q=5 feasible. Example self p=13,k=5,n=3,H=18,s=1: q=(12,3,3), N=(0,10,10). Normal to marked: 10<=8+1+floor(11/11)=10. Ordinary to ordinary: 10<=8+floor(12/2)=14. Same-column components vanish.

Independent Python unreduced-equation regression modulo 1009 with actual shared owners in self cases: 14 actual catalog examples; full column ranks in order 150,798,30,36,360,22,30,33,40,115,125,36,44,26. Not a replay of all 398 new matrices. The prior pooling lemmas remain dependencies. The global geometric proof candidate is not independently certified; no claim of new literature originality or official acceptance. No changes to H2, Lean or official submissions. Official statement checked 2026-12-17: 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), D=2abc+1, fixed grid factors must work for every complex tensor. Grid transfer follows from a nonzero abc-minor of degree <=2abc and interpolation; it does not give that rank itself. Next: unsplit targets for 561 distinct residuals; coupled witnesses or exact replay for 200 residual self tests; global geometry.
