# Uniform finite-tile reduction for arbitrary h, verified h=3,4,5, and compressed three-jet packets

Target Arxiv.0805.3777.isGenericRank_of_le_critical. Original open. Start ledger c6d5f7bc269bcebf4af8a67e67400344a1317af6; prior threejet-steiner-transfer ce450a7e388873965da0d59fd6b95fb7e4e60533, two-jet 20670a5cad6e2525cfac35bf4f52960dea814516. Friedland https://arxiv.org/abs/0805.3777 ; Abo-Ottaviani-Peterson https://arxiv.org/abs/math/0607191 ; exact target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ . Abstracts, formal target and ledger checked; not independent full historical or literature audit. All results below concern actual shared x,y, not independent generic N_i.

## 1. Arbitrary h: finite-type theorem

Work over C. Assume 3<=a<=b<=c<=(a-1)(b-1), expected r=ceil(abc/(a+b+c-2)), s=a+b-2, K=ab-r>=s, r>=a. For generic r marked rank-one pairs x_i,y_i, V=ann of all pairs (dimension K), N_i=V intersect both annihilator conditions (codim s), pi_i quotient. Phi_(k,h) on V^h maps (H_0,...,H_(h-1)) to pi_i(sum u_i^l H_l), i in selected k. Rank at most min(ks,hK). For k<=h, distinct-node scalar evaluation V^h->V^k surjective, so rank ks if k<=h. The proof for general h>=3 and h<=k<=a follows conditional finite types below. (The k<=h assertion requires k<=r and K>=s, as here.)

Specialize first k pairs to matched coordinate axes. Each entry of H(t) of degree<h has: h free coefficients unmarked/unmarked, h-1 if one marked index (one root), h-2 if two distinct marked indices (two roots), zero at matched diagonal by scalar identity for all t. D=hab-k(a+b+h-2). The r-k backgrounds each impose an actual scalar polynomial identity x^T H(t)y=0, h rows.

Partition marked labels into groups of h, except one exceptional group e in h+1..2h-1 if k mod h !=0. Corresponding row and column partitions identical on labels. Unmarked rows/cols: groups of h plus remainder i,j<h; attach the remainders to exceptional group if present. If no exceptional group, all unmarked coordinates remain separate. Tile the matrix accordingly. Each tile has separate entry variables. A probe with x supported in its row set and y in its column set measures exactly that tile, no cross-tile entries. Outside the exceptional diagonal tile every tile is made of types below with D_tile divisible by h; unmarked/unmarked handled by one coordinate probe per entry. In presence of exceptional group, use types for ordinary/exceptional-marked cross h x e, ordinary-to-unmarked singleton, exceptional-to-unmarked group h, exceptional-to-unmarked remainder treated by subdividing the ordinary-to-boundary rectangles into their marked and unmarked parts. Exceptional diagonal together with unmarked remainders is ONE final tile. Its D may not be divisible by h. Transpose allowed.

Finite certificate types:
* disjoint marked rectangle h x m, h<=m<=2h-1, roots distinct across row/col labels;
* matched diagonal h x h;
* exceptional diagonal e+i x e+j, h+1<=e<=2h-1 and 0<=i,j<h;
* exceptional wing e x h unmarked columns;
* ordinary wing h x 1.
Total h^3-h^2+2h+1. Each has D_tile variables. Need q=ceil(D_tile/h) literal rank-one probes with full column rank, and if h does not divide D_tile, first h(q-1) rows independent. For divisible D_tile square invertibility already gives every prefix. Then for any whole tile count all but the exceptional final tile have h rows per probe; order exceptional last, concatenate. Every prefix of hq rows has rank min(hq,D) up to total saturation. Pick the first r-k probes, or if more than enough add arbitrary backgrounds. For fixed nodes in each certificate, all matrices are integer polynomials in nodes and probe factors; nonzero minors over a prime imply corresponding integer polynomial nonzero. The node open conditions for all tile occurrences are simultaneous: each is a nonzero polynomial in the full common node variables after relabel, finite product nonzero; background factors independently chosen on assigned supports. Thus one witness in actual common factors for ambient original coefficient equations. Intersect with nonempty generic marked-pair rank r and generic N_i-dimension opens. The nullity is exactly [D-h(r-k)]_+=[hK-ks]_+, by the upper rank and dimension count. This is an arbitrary-size mathematical reduction, not finite extrapolation. Conditional on all finite types for the chosen h, it proves Phi_(k,h) rank min(ks,hK) for all k<=a. For k>a saturation follows by monotonicity if ceil(hK/s)<=a (not all k>a).

## 2. Verified local types h=3,4,5

Deterministic integer probes: for arm string X or Y, probe index i and coordinate j (zero based), take 1 + big-endian integer of first 8 bytes of SHA256 ASCII "Friedland-tiles-v1:<arm>:<i>:<j>" mod 100. Nodes for marked labels are successive positive integers, disjoint sets for off-diagonal tiles. Polynomial basis per cell t^d times product(t-u) of forced roots, omit matched diagonal. Literal coefficient matrix entry in row (probe l, degree z), column (i,j,basis polynomial f): X_li Y_lj [t^z]f. Exact modular Gaussian elimination. h=3: 25 types each prime; h=4: 57; h=5:111. Both primes10007,10009 all PASS, 386 total types, total rank74738, 15916 probe prefixes certified (square cases by invertibility, rectangular last prefix directly). h5 first run timed out after 108/111 types on second prime; remaining three completed separately; combined log all pass. Thus unconditional Phi_(k,h) maximal for h=3,4,5 and k<=a with the stated actual factors. No claim for arbitrary h>=6.

## 3. Row-compressed three-coefficient theorem with k>a

Additional theorem: if 3 divides k, k<=b, 2k/3<=a, k<=r, Phi_(k,3) has maximal rank min(ks,3K). For k<=a previous result. Otherwise partition k=3n labels into n groups of three. Choose m=k-a groups using 2-dimensional row spaces, other groups 3-dimensional row spaces. Since 1<=m<=n, dimensions sum to a. All groups use 3-dimensional mutually disjoint column spaces, with b-k unmarked columns. For compressed rows choose x=(1,0),(0,1),(1,1); ordinary row factors and all selected column factors coordinate basis within their own group. Distinct nodes. For any tile with row groups and column groups, impose all row/column evaluations from labels supported there, and scalar polynomial identities for matching groups included. Different tiles disjoint in entries; first k scalar identities local to diagonals. Desired degree<3 dimension D_tile=3ab-3n_row*b-3n_col*a-3n_diag in tile dimensions; checked finite tiles below.

Base types: ordinary diag3x3 D6, ordinary foreign cross3x3 D9, compressed diag2x3 D0, ordinary wing3x1 D6, compressed wing2x1 D3. All have exact background prefix per probe 3 by square full matrices. A compressed foreign cross2x3 has D3 but a single probe cannot kill all 3: row constraints give a common affine vector f(t) spanning the 1-dimensional degree<2 row module, each column (t-v_j) f(t) times one scalar. Any scalar probe has common linear factor x^Tf(t), rank at most2. Thus must combine compressed tiles, not declare them individually full.

Five combined base types, each with full selected-constraint kernel dimension and full square rank-one background coefficient matrix at fixed integer factors and nodes, both primes:
(1) two compressed row groups vs a foreign selected column triple D6;
(2) three compressed row groups vs a foreign triple D9;
(3) two compressed row groups and their two own column groups together, diagonal zeros, reciprocal crosses D6;
(4) one compressed and one ordinary row group vs a foreign triple D12;
(5) same row pair vs the own ordinary triple D9.
All factors literal x above, y coordinate, nodes 3*groupLabel+i+1 for i=0,1,2. Probe generation as Section2. Exact script computes nullspace of actual selected constraints then exact rank of scalar identities on it. Rank witnesses give nonzero minors over C.

Tile entire selected-column region:
* m>=3: for each column triple, compressed rows excluding own compressed diagonal number m or m-1 >=2; partition into pairs/triples. Use (1),(2); ordinary rows independently diag or cross. Own compressed diag zero.
* m=2: pair both compressed rows for ordinary column groups; for their two column groups use reciprocal tile (3). Ordinary rows independent.
* m=1: a>=3 implies at least one ordinary group o. For each ordinary column triple, combine sole compressed row and row group o, use (4) or (5). For compressed own column triple, its diagonal zero and ordinary foreign cross independently. Other ordinary rows independent.
* unmarked columns singleton wings for every group.

Every tile D divisible3. Sum D=3ab-k(a+b+1), since each row evaluation contributes 3*b per group across its column tiles, each col eval 3*a per group, each diagonal scalar extra3 per group. Use prefix of r-k actual scalar background probes, same simultaneous nonzero opens and rank-count argument as Section1. This proves the stated uniform compressed theorem. It does NOT claim maximality for k not divisible3 and k>a, or k>b.

## 4. All-format sufficient bounds and an exact arithmetic limitation

For each h=2,3,4,5 let k_h=ceil(hK/s) when k_h<=a; h2 always valid. For h3 also allow k3'=3ceil(K/s) if k3'<=b and 2k3'<=3a. For h1 use k0 from intersection theorem. Take smallest certified cost for each width. Assign disjoint groups of these mark counts to direct-sum third-axis blocks of widths h, all other pairs impose scalar identities on every coefficient. Each block full by local theorem, actual common factors simultaneously generic. Equivalently force h-fold roots by local jet inversion and row scaling eps^-j, higher Taylor terms vanish, and distinct centers. Any nonnegative integer packet counts with total width>=c and total cost<=r proves original rank (projection from larger width if needed). No assumption of parity in this criterion.

In particular q=K/s integer: EVERY critical expected format with this condition is full. r>=c q. For even c use c/2 blocks of width2 costing2q, 2q<=a since K/s<=ab/(c+s)<a/2. For odd c use (c-3)/2 width2 plus one width3 costing3q. 3q<=b: if a<b then 3a<=a+2b-2, so 3ab/(c+s)<=b; if a=b then 3ab/(c+s)<=3a^2/(3a-2)<a+1, and 3q integer. 2(3q)<=3a. Hence compressed three-coefficient theorem applies without k<=a restriction. Example previous obstruction (5,8,9;r18), s11,K22,q2, k3'=6>a, uses compressed local 6. No literature novelty claim (may be covered by prior divisible cases).

Exact limitation: perfect rs=cK and reduced q=p/d. Any block-supported third-factor decomposition with disjoint label groups (each block of width h_j and count m_j) needs m_j s>=h_j K, as V dimension K and each label contributes at most s. Sum equality forces m_j=h_j q for every block, so d divides EVERY h_j. If d>H, no disjoint-support method using widths<=H can prove that perfect format even if all local ranks maximal. Example (5,18,49;r63), s21,K27,q9/7, all axes nondivisible, requires width multiple7. Thus extending finite h alone cannot give a global proof unless arbitrary h and arbitrary mark counts are settled. Need coupled transfer rather than repeating fixed families.

## 5. Further actual transfer target
Use local row-independent blocks h_j with m_j=floor(h_j K/s) in the proven range. Local kernels W_j dimension d_j=h_j K-m_j s<s. Append any one unused mark i in same block (m_j+1 must be in proven range): its generic evaluation map E_ij:W_j->V/N_i is injective, because enlarged actual local map has full columns; all such conditions simultaneous. This is stronger than an arbitrary rank count but does not prove independence between different images inside one quotient. If L leftover marks, actual residual map on direct sum W_j is (sum_j E_ij(z_ij) w_j)_i where each z_ij is an actual block of a common third factor. Unknown dim sum d_j, equation count Ls, difference Delta=rs-cK. Need simultaneous transversality or higher-order transfer; per-edge injectivity does not suffice. This is general sufficient reduction, not proof of universal full rank.

## 6. Executed exact audits and artifacts

- deterministic finite types: 386 PASS at two primes; 15916 certified prefixes; h5 timeout resumed last three as above.
- compressed types: 14 base checks (12 as expected maximal/zero, 2 controlled cross2x3 rank2 not rank3), 10 combined literal exact checks PASS. First attempt deliberately asserted independent cross2x3 and stopped; obstruction analyzed, base check rerun explicitly both primes; preserved failed log.
- independent random actual shared-factor local checks: 280 h3/4/5 +32 compressed, all exact expected rank at GF10007/10009; fixed seed73417.
- packet arithmetic scan 52952 triples 3<=a<=30,a<=b<=45,b<=c<=min((a-1)(b-1),100): old (width1/2/previous3) costs 3848 sufficient, new 8701, 4853 beyond old packet criterion; all2041 integer-q cases passed. This is not literature novelty or all-method coverage. No universal rank from scan.
- local lean/lake unavailable, no Lean or official checker; no old repo writes. Full scripts/logs in local ZIP, proof and hashes shared. Code/log SHA256:
friedland_hjet_tiles.py 7225e3a38dfd345cf9ed72aa0a18c1777bf1672942090c78d4c66465db2b7123
friedland_hjet_tiles.log 518bfa3731b3017e4d288b59236ffd099459ac4aebffad7d97dc1cba82ca0924
friedland_hjet_tiles5.log ed18693d98ad6c63f63f5a4985254b7da777b617141d80efad5e17448f57dd64
friedland_reduced_threejet.py e41f3ce47abbc0f89bf673c9d3cde9987e32732a928e8ba8d5960dbb9b7729e4
friedland_reduced_threejet_base.log 73eb283528df3021892eb63d7104cb2661237d93f16cc9ee7f65a70c2f1f8f15
friedland_reduced_threejet_packets.py f63674ccc707bb9cac25203630efb5d74013a5c635c9c17ffa711c0ba9d4b30b
friedland_reduced_threejet_packets.log 6af13700f5211fd94df0fe98d51a2ac3ebea7756788914ebfd1395d70d8da5fa
friedland_hjet_global_audit.py a0e3a1def0fa36a7c7983157d6f771deb74595fd2d3c4fda0165c8864d24d640
friedland_hjet_global_audit.log cc061082bbe8459e728532bb28d081fedabdf11c190f55ac09ae8498ffe865f9
Remaining arbitrary h, k above the proven range, nonintegral budgets, coupled residual rank in all formats, geometry Lean. Original O.
