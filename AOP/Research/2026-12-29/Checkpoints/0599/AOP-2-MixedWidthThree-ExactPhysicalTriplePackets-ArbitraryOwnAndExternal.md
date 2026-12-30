# Exact mixed width-three by physical triple packets, arbitrary own count p>=3

30 December 2026 JST. New PAPER theorem for shape a×3×C with p full tangent OWN marks and q external pure AC radial fibers (entire middle axis). For 3<=p<=min(a,C), exact mixed conormal dimension is max(0,3aC-p(a+C+1)-3q) for EVERY q. Proof uses only five UNIVERSAL small characteristic-zero motif minors (exact GF1009 witnesses), not any scan of formats. p<3 has separate exact formula. This implies uniform global exact thirds r=p B/3 when B divisible3, and other same-sign split gates. Does not solve mixed-sign parent coupling itself. No Lean.

Dependencies: elementary actual own-coordinate pencil model (parent independently accepted width2 source), generic rank-open argument, five fixed motifs preserved in AOP-2-MixedWidthThree-UniversalCrossAndCoreMotifs-GF1009.raw.json (2439B) and ...-Replay.js (1298B). Their exact determinants below. No previous AOP global theorem assumed.

## 1. Actual own conormal cells and mixed variable count

Choose p own marks e_i⊗y_i⊗f_i, first/last coordinate basis independent (p<=a,C), generic middle y_i∈C³ distinct, every three independent. Dual tensor cell T_{ij}∈(C³)^*. Own tangent constraints give:
- own diagonal i=j<=p: full vector zero (middle arm).
- own offdiag i,j<=p,i!=j: line L_ij=ann(y_i,y_j), because own A/C arms at different owners; identify line generator y_i×y_j (standard dual coordinate form).
- own row i<=p, ext C col j>p: plane H_i=ann(y_i), dim2; ext A row, own col j analog H_j.
- ext×ext: arbitrary vector dim3.
All cells independent as separate variables; exact own conormal dimension
    D=p(p-1)+2p(a+C-2p)+3(a-p)(C-p)=3aC-p(a+C+1).
Outside pure x⊗z fiber imposes actual entire vector evaluation sum_{ij} x_i z_j T_ij=0 (three conditions). Want exact rank min(D,3q) for q such tests. We construct a sequence of genuine pure evaluations each removing3 dimensions until possible final partial packet (or two-step rank3 then1 at end). Any prefix q thus proves required generic rank via nonzero minors. Every variable described below is actual residual conormal coordinate, not arbitrary independent row constraints.

First clear all ext×ext cells by pure coordinate tests, exactly rank3 each.

## 2. All own-core lines via universal small motifs

Partition p own labels into triples, plus at most one block of size4 if p≡1 mod3, or size5 if p≡2 mod3. This always possible for p>=3 (e.g. p4 or5 itself; p=3q+m with m1/2 replace last triple by4/5). First choose generic y satisfying all fixed motif minor opens described below simultaneously, and any triple independent. For each ordered pair of DISTINCT label blocks, one block size3 (only one nontriple block). Cross own-core grid consists only of independent line variables generator y_i×y_j, i in row block, j in col block. Use actual pure evals x supported on that row block only, z on col block only. Exact universal motifs 3×m for m=3,4,5 have m tests giving full rank3m (transpose for opposite orientation). Saved raw includes two actual middle-label sets y,z (here these are middle vectors, not last factors), test coefficients xs,zs, determinant selected square. The small determinants mod1009:
    cross 3×3 det425, 3×4 det519, 3×5 det102.
They are nonzero polynomials of actual middle labels and test coefficients, hence nonzero characteristic-zero rank witness. For generic shared y, the rank-open existence of suitable test choices is nonempty per subblock (coefficient polynomial not all identically zero), finite intersection in actual middle-label product. Distinct block-grid supports disjoint, so all square prefixes of tests remove3 dims. Actual tests can be chosen separately after shared generic y fixed.

Inside a triple {i,j,k}, actual test (e_i+e_j)⊗(f_j+f_k) hits three directed lines (i,j),(i,k),(j,k), diag j,j zero, their three cross products independent since middle y triple independent. Reverse test (e_k+e_j)⊗(f_j+f_i) kills remaining three. Inside block4: universal saved actual coefficient determinant rank12 for four tests det61 (GF1009). Inside block5: saved prefix six tests rank18 det496, full seven tests rank20 det983; thus leave after first six a 2D residual core, with a further generic pure test giving eval rank2 on it. These witnesses are generic shared-label rank opens by same polynomial argument. Fixed universal motifs only (size<=5), no larger size scan. Replay computes exact selected minor determinants on given factor arrays (all five reproduced). 

After these operations every own×own line killed except when p≡2 mod3, in which case only the 2D core residual from the unique size5 block remains. Save it for later packet. All preceding actual evaluations rank3 each. No ext cell involved because support purely own rows/cols. In the mod2 case the restriction of a generic own-supported pure test (x_own,z_own) to that residual has rank2 (nonempty open by saved seventh-test witness), with some image plane P in C³. Choose such test in generic open also requiring all pairwise coordinate differences x_i-x_j and z_i-z_j for own indices distinct (finitely many nonempty polynomial opens). We may fix this chosen test now for later combination with one external residual line.

## 3. Ext-columns/rows: own-plane reductions

For each ext C column k, group p own row indices into triples plus leftover m=p mod3 indices (leftover subset can be chosen freely in advance, any m own indices; remaining p-m divisible3). Each triple of planes H_i,H_j,H_l (dimension2 each, triple intersection zero) killed by TWO actual pure evals with same z=f_k and x supported on these indices, two coefficient rows e.g. (1,1,1),(1,2,3) with 1D null and all null entries nonzero. If both vanish then the three plane vectors are proportional to one common vector in triple intersection, zero. Hence rank6 (each step3). Analogously group each ext A row's own columns with x=e_u fixed and z combinations. These tests never affect core or ext×ext; all groups disjoint support.

If m=0, all such cells cleared.

If m=1, leave one freely chosen own index i per ext column and per ext row; residual is a free plane H_i in that cell.

If m=2, leave two freely chosen distinct own indices i,j per ext col/row, then one actual evaluation combining them with equal coefficients. H_i+H_j=C³, so rank3, leaves one scalar line L_ij (two residual cells opposite vectors u,-u). Thus each ext column/row now contributes one residual scalar line of chosen type L_ij. Only the residual cells described remain plus possibly 2D own-core residual (m2).

We specify leftover labels so subsequent packets give full rank. Choices do not affect exact initial triple grouping. For residual column plane, arbitrary pure combination with x_own containing its own index coefficient nonzero gives its eval coefficient x_i z_column; for residual row plane analog x_row z_i. For residual column line (two own cells opposite), coefficient (x_i-x_j) z_column; row analog x_row (z_i-z_j). We can fix generic own x,z with all values nonzero/differences nonzero, then choose each selected ext row/col coordinate coefficient independently. Pure test can thus assign arbitrary scalar weights to any selected remaining residual blocks and zero to other residual blocks, when own core is zero. Cross ext×ext killed, own×own killed, and all other own/ext cells killed; therefore no unwanted contributions. This is an exact evaluation on actual residual conormal, not an assumption of independent scalar weights before elimination.

## 4. Finish residual packets (INCLUDING mixed core in mod2)

Case m=0: all variables killed already.

Case m=1: own core entirely zero. Group remaining ext-row and ext-column plane blocks into groups of3, choose distinct own label indices 1,2,3 for each (y independent). Need not distinguish whether a block is row or column. Two actual pure tests with coefficients (1,1,1),(1,2,3) on these three blocks realized by preceding paragraph; their common vector proportionality proof gives rank6, each step3. If only two residual planes left, choose distinct labels, one eval rank3 (sum planes full), leaving one-dimensional common line; another with different ratio kills it rank1. If one plane left one final eval rank2. So all tests rank3 before final possible partial. This works for any number of external rows/cols, including zero.

Case m=2: own core residual exactly 2D (size5 block). If NO ext residual line exists (a=C=p), final saved seventh-type core eval rank2, done. Otherwise choose the designated actual own-only core test (generic differences, rank2 image P) from §2. Among three independent line types L_12,L_13,L_23 (since y1,y2,y3 independent), at least one not contained in P. Designate ONE ext column or row residual and choose this pair as its leftover type in §3 (all choices may be fixed before actual external tests). Extend the selected core test by a single nonzero ext coordinate at that column (respectively row), keeping the other vector supported in own coords. Its image on core unchanged exactly, on the chosen residual line coefficient nonzero by generic own differences, on every other remaining residual block zero. It therefore maps the 2D core plus 1D line direct sum isomorphically to C³ (P plus complementary line). One physical test removes rank3; core and that line now dead. No ext×ext or other residual terms interfere. For all other residual ext lines choose their types in groups of3 as L_12,L_13,L_23, independent; one physical test with nonzero coefficients on the three (using §3) kills all. For final one or two residual lines choose distinct independent types, one final test rank1 or2. This covers all counts, no duplicate line capacity assumption. The needed pair choices fixed in advance after core generic y/test selection, before clearing ext-plane groups. Core rank2 test may be chosen generic all own coordinate differences nonzero because it is a nonempty open from size5 motif; finite intersection.

Consequently sequence clears every variable, each test contributes rank3 except at most final test rank1/2. Every prefix of length q gives exact min(D,3q). These are true pure external x⊗z factors with entire middle contribution. Rank-open argument gives generic result across own plus external parameters; coordinate support choices need not persist in final generic tuple.

## 5. General p<=k independent middle labels (extra exact formulas)

For middle dimension k arbitrary, if p<=min(k,a,C) own three factor coordinate labels can be independent simultaneously, choose middle basis y_i=e_i for i<=p as well. Then each middle component j<=p of conormal is matrix zero in own row j and col j and other p-1 own diagonals, dimension (a-1)(C-1)-(p-1). Component j>p only all p diagonal cells zero, dimension aC-p. Every external pure x⊗z test generic restricted to either component family has rank min(q,dimension), since pure test covectors span dual quotient; common rank opens meet. Exact mixed conormal
    p max(0,(a-1)(C-1)-(p-1)-q)
       +(k-p) max(0,aC-p-q).
This includes width3 p0/1/2 and equals expected if p=k (component dimensions identical). It is NOT generally expected for p<k when the two component room signs differ. Width3 main p>=3 theorem includes p=k and goes beyond.

## 6. Consequences and scope

For parent B axis split into width3 blocks each getting p own marks with 3<=p<=min(a,C), other parent owners supply same generic simple AC radial fibers. Local conormal dimension exactly max(0,3aC-p(a+C+1)-3(r-p))=max(0,3(aC-r)-p(a+C-2)). Simultaneous opens in actual parent x,z factor product as before. Thus uniform B divisible3 and r=p B/3 expected for all such p and both signs, including noninteger density thirds. More generally any mixture of width1,2,3 blocks with exact local theorems and SAME sign room gives true parent expected rank. Mixed room signs require new physical coupling; p>min(a,C) outside this proof. The five small motif finite determinants lift to Q because coefficients integral and minor nonzero mod prime1009. No other numerical proof or universal claim.
