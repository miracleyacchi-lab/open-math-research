# Independent mathematical audit — literal K12 path-translate profile loss

2027-01-02 UTC. Independently read exact mixed block roster source `/tmp/aop-universal-mixed-binary-ternary-path-original.md` SHA256 e59a26931ae56fac4d1e3e3655def01814df96258601899e1b9b9f12a559cbd7 and CP1919 `/tmp/aop-CP1919-P95Z/PHYSICAL.md` §§2–3. PASS of the proposed path-loss bound with use of ACTUAL color image index. This is deterministic existence of a valid translated roster, not numerical rank/statistical evidence or random genericity. No previously accepted rank replay.

## 1. Uniform translates and exact edge-cover probabilities

In one literal mixed 2/3 coordinate block, use the additive abelian coordinate group T_grid, path vertices p_0=0,p_1,...,p_K from changing each actual physical factor once by its cyclic successor, and homomorphism F of e59a whose F(p_j) are all distinct. Let c=|im F|=[T_grid:ker F], NOT necessarily the ambient color group size (surjectivity was not asserted in the original theorem). For each genuine coset g+ker F, the paths I+p_0,...,I+p_K for I in that coset stay pairwise vertex-disjoint by the original distinct-color proof, with cardinality |ker F| unchanged. Choose among these c actual cosets uniformly, independently between different literal blocks if desired. A fixed vertex v lies in this translated roster for exactly K+1 cosets: F(v)-F(p_j) are distinct. Hence probability (K+1)/c.

For each actual physical axis i, there is a unique designated step j whose change is the successor e_i, and a fixed directed edge v→v+e_i is traversed iff the start v−p_{j−1} belongs to the chosen coset; probability exactly 1/c. If axis is binary, both directed orientations use its successor; the two favorable cosets are distinct because F(e_i)=F(p_j)−F(p_{j−1})≠0 (and because disjoint actual paths could not both traverse them). Thus the corresponding undirected binary adjacency has probability 2/c of being a consecutive edge. In a ternary block, any two distinct coordinates have exactly one cyclic successor orientation from one to the other, giving probability 1/c. This argument uses literal coordinate edges and actual per-block chosen factor order, not artificial all-factor change order.

## 2. Exact K=12 color indices

Let t be the number of ternary axes among twelve in the block. In e59a §2 choose more numerous block size as horizontal q_h, less numerous vertical q_v; tie may choose either. With a=max(t,12−t), b=12−a, L=ceil(a/(b+1)), the ambient color size q_h^r q_v^s (minimal powers at least L+1 and b+1) is exactly
    t = 0  1  2  3  4  5    6       7  8  9 10 11 12
    N =16 24 24 36 36 36  (18/24) 24 24 36 36 18 27.
For t=6 the binary-horizontal tie gives18, ternary-horizontal tie24. Since 13 distinct path colors are in im F, actual index c≥13 and c divides N by Lagrange. For the all-binary case N=16 hence c=16. In every other case N∈{18,24,27,36}; its divisors at least13 are all at least18. Thus c≥18 in every mixed or all-ternary block without a surjectivity assumption. The slight possibility c=18 for ambient N=36 does not harm the bound.

## 3. Literal 26-cell profile internal edges and expectation

Choose both special coordinate bits of each of the six actual special factors P1,P2,S,R,V,F from a single 2- or 3-coordinate block of that physical axis. In a fixed selected address, all remaining address coordinates are fixed actual coordinate products, so each 26-cell profile lies wholly in ONE literal block. Each has at least 47 distinct undirected within-profile coordinate adjacencies:
- Eight BASE rows R=0, all P1/P2/S bits, form the 3-cube with 12 edges. Each of two V coordinate copies gives these, 24 distinct edges.
- Five actual R=1 leaf rows each attaches to its genuine same-other-bits BASE row by changing R alone; two V copies give 10 edges.
- Every one of the thirteen prefix rows has both V coordinate bits, giving 13 further edges along V.
These sets are distinct (different changed physical axis or distinct cells). Other internal adjacencies only improve the result. Spare F=0 is fixed and no variation of old labels/rank assumed.

For any subset S of coordinate cells and any disjoint path roster, the number of paths hit by S is at most (#covered S vertices)−(#covered internal consecutive edges of S): each individual path is a simple chain and this difference counts the connected components of the induced subset of its path. A hit path has at least one component. Sum over all roster paths. For one profile, using the 47 guaranteed edges, expected paths hit therefore at most
    (26·13−2·47)/16 = 15.25, all-binary block,
    (26·13−47)/18 = 97/6 < 17, any other block.
The bound uses actual c from §2 and each guaranteed edge's probability from §1. Mixed binary edges may have probability2/c but only1/c is needed. Distinct profiles by distinct address coordinate; even if several lie in same block, linearity of expectation applies. The number of paths hit by their UNION is ≤ sum over profiles, so expected total ≤(97/6)U. Some choice of one actual coset per literal block has loss at most floor(97U/6)≤17U. This is an existence proof by finite averaging of cardinalities, no unsupported rank probability. Every chosen coset has the original roster cardinality, and paths across different actual blocks remain disjoint.

## 4. Exact consumption in CP1919

Choose translated roster after fixed profile cells; each of the two partial coordinate paths has at most K+1 vertices, hence removes at most 2(K+1) further paths from this disjoint roster. The original all-target assigned label path count E can therefore be guaranteed by
    T≥E+17U+2(K+1)
instead of E+26U+2(K+1), with K=12 here. All profile/radial selector full-support capacity guards, corrected active-only quotient rank and old anchor/Rado gates remain exactly as before. In particular this does not justify reducing varying-support reserve; the separately independently audited address-subbox refinement can be used under its own scope. The literal telescoping per assigned target uses its actual block path order as e59a §3, which remains valid under coset translations. Profile choice and translated roster are part of finite coordinate witness, while actual original core/anchor product rank opens lift exactly as CP1919; no arbitrary genericity intersection has been introduced.

Result: independent K12 path-loss refinement PASS. This proves the local combinatorial capacity improvement, not automatically an all-order or complete K12 ordinary theorem.
