# Actual ternary marked auxiliary leaf by disjoint-label rectangular blocks and directed head packing

2027-01-01 JST. Extends CP0845 true width-three marked rank to genuine other-axis auxiliary fibers under explicit divisible-rectangle gates. Two fixed small exact rectangular determinant seeds, not a shape sweep. No general all-marked rank or AOP completeness claim.

## 1. Setup and theorem

Vector dimensions (3,B,C). t full ordinary tangents, u ternary-axis auxiliary pure-core full fibers, v B-direction full fibers, w C-direction full fibers, all actual independent marked physical data. Put m=t+w,n=t+v,p=B−m,q=C−n. Require m<=B,n<=C. Additional sufficient gate:
- t>=3; each of v,w either 0 or >=2; and 3 divides each of t*v,t*w,v*w.
- OR t=0; each of v,w either 0 or >=3; and 3 divides v*w.
Then actual generic rank is exactly
  min(3BC, t(B+C+1)+v B+w C+3u).
This is a broad local theorem for arbitrary dimensions within gate; no assertion outside it (especially arbitrary nondivisible extra rectangles, singleton extra count, or t=1,2).
Specialize ordinary core y_i=e_i,z_i=f_i, C-aux labels to extra distinct rows and B-aux labels to extra distinct cols. First-axis vectors x_l generic in C^3, same x_l on both row and col for ordinary l, all owner labels distinct otherwise. Every 3 distinct x_l independent on nonempty open. Conormal H valued in (C^3)^*:
- t genuine ordinary diagonal cells zero (radial full arm);
- every other constrained row×constrained col cell one scalar along W_{ij}=x_i^perp∩x_j^perp (different owner labels);
- constrained row×free col or free row×constrained col plane W_i=x_i^perp (2 free scalar coordinates);
- free×free 3 variables.
Thus raw no-u rank mC+nB+t=t(B+C+1)+v B+w C, independent literal cell conditions. Need an ordered actual pure mark sequence each kills3 independent conormal dimensions, except possibly last1/2, which proves all u by prefixes or append. 

## 2. Exact physical complete disjoint-label rectangle block seeds

For rectangle whose row-owner labels and col-owner labels disjoint (within each side all distinct), each cell variable line spanned by cross product x_i×x_j for actual x's. Using an actual pure mark y=ΣY_i e_i,z=ΣZ_j f_j entirely supported in that rectangle gives 3 rows with column at (i,j) equal Y_i Z_j (x_i×x_j), literally. For a 2×3 block exactly 2 such marks suffice, and for 3×3 exactly3, by following explicit nonzero INTEGER determinants. Input lists row vectors x, col vectors y, mark row coefficients Y, col coefficients Z:
2×3:
 x=[[1,0,0],[0,1,0]], y=[[1,2,1],[2,5,1],[4,3,1]],
 Y=[[1,1],[1,2]], Z=[[1,1,1],[1,2,3]].
Determinant of 6×6 stacked physical evaluation rows (mark-major, coordinate 0,1,2; cell row-major) is −82.
3×3:
 x=[[3,13,10],[6,3,9],[7,9,7]], y=[[12,3,9],[4,11,6],[6,8,8]],
 Y=[[2,9,11],[8,10,4],[6,7,6]], Z=[[11,7,7],[10,11,3],[3,9,5]].
Determinant of corresponding 9×9 matrix is 573151101810275067049547071488.
Exact determinant replay (integer Bareiss, no float) provided. Transpose gives 3×2, cross-product signs do not affect rank. Every row full independence means each ordered prefix contributes exactly3. The fixed mark coefficient lists prove nonempty determinant open in actual x parameters for each block. Do not force the same inconvenient x values across blocks: intersect finitely many such polynomial nonzero opens in common owner-vector parameter space, along with every-three-independent condition for strip and ordinary geometry. Each separate block has distinct labels within union of its row/col, so nonempty witness valid even if labels appear in other blocks. Chosen mark coefficient pairs can be fixed as above independently by block; all pure supports inside block.
For any rectangle both side counts>=2 and area divisible3, at least one side divisible3. Partition that side into triples; other side length>=2 decomposes into pairs and optionally one triple (odd length>=3). This tiles by 2×3/3×2/3×3, each rank3 without remainder.

## 3. Constrained head and free-core cells

Partition head rectangle into ordinary t×t and three extra rectangles (ordinary rows vs extra cols, extra rows vs ordinary cols, extra rows vs extra cols). Each nonempty extra rectangle has disjoint row/col owner label sets, both sides>=2 by gate, and area divisible3. Kill all their scalar variables by §2 (every block rank3 exact, no cross-support outside block). If t>=3, handle ordinary head graph via CP0845 exact Gardner transitive triple packing, each mark supported on rectangle of directed triple+zero ordinary diagonal; leaves no arcs for t≡0,1 mod3, two reverse arcs for t≡2 mod3. No extra rectangle variables touched. If t=0 all head rectangle just extra, no leave. Also kill each free×free core basis cell with one mark rank3.
Subsequent leftover head repair is needed only t≡2; the condition 3|t*v,3|t*w then forces v,w multiples3, hence constrained row/col counts m,n both≡2 (as ordinary t). All needed shared ordinary heads exist because t>=5, and extras already zero. 

## 4. Strip plane packing in true common physical data

Use CP0845 actual two-mark triple-plane trick: with three plane cells A in W_i,B0 in W_j,C0 in W_k for distinct owner labels, sum marks evaluating A+B0 then B0+C0 have rank3 each (first leaves W_ij line, second direct with W_k). Across different strip coordinates a pure rectangle realizes sum if the crossed strip cells already zero; across opposite strip orientations extra terms are double-constrained and free×free, already killed except possible ordinary reverse leave addressed first. Planes within same coordinate pair via one product as in CP0845. 
Cases:
(a) t≥3 and t≡1 mod3. By gate v,w multiples3, hence m,n≡1. Per free column (row strip size m), or per free row (col strip size n), leave ONE chosen shared ordinary head plane, group all other planes into triples and kill with two marks each. Group outstanding planes across strip coordinates in triples, pick three distinct shared ordinary heads within each group (t≥4), so crossed variables already killed if same orientation, and head/core zero if opposite. Then two-mark plane trick. Last1 plane kill rank2; last2 planes first sum rank3, then last line rank1. All earlier ranks3. 
(b) t≥3 and t≡2 mod3. Both constrained counts≡2 because v,w multiples3. If p+q>=1, choose distinguished literal strip coord, leave two shared ordinary head planes with distinct heads outside the two endpoints of head reverse arc leave. Group remaining (m−2 or n−2) planes into triples. Use CP0845 §5 actual two reverse-line+plane repair marks, filling 3 each (all extra rectangles already zero, crossed strip cells killed). For every other strip coord leave two shared ordinary head planes, group rest into triples. Group leftover coordinates in triples, choose same pair at first/third coords, disjoint pair at second (four distinct shared ordinary heads, t>=5). Combine two first planes and one second plane, then two third and other second plane by same two-mark trick with crossed cells already killed because omitted sets disjoint for involved coords. Last1 coord gives3 then1; last2 coords gives3,3,2 as CP0845. If no available strip coords, use exact CP0845 unprocessed ordinary directed triple + reverse-line repair (3 then2); extra rectangles already zero, does not touch them. 
(c) t multiple3 (including0). No ordinary reverse leave. Gate 3|v*w implies at least one of v,w multiple3, so at most one of m,n is not multiple3. Each literal strip coord with divisible3 constrained count is filled in triples. If remaining orientation count≡1, it is >=4: per coordinate leave one omitted owner, group others triples, combine leftover planes in triples of coordinates choosing distinct heads (then at most final1/2 as (a)). If count≡2, it is >=5 under gate (t≥3 plus extra>=2 or t0 nonzero count≥3). Per coordinate leave TWO omitted owners, group other planes triples; combine leftover coordinates in triples with same/disjoint alternating pairs of four distinct owners exactly as (b), without need for distinguished reverse leave. Last1/2 coords same repair. If m or n=0, corresponding empty strip omitted. Thus all actual mark ranks3 except permitted final1/2. 
All strip manipulations use only true uncoupled plane variables before the sums; when taking crossed rectangles ensure only selected omitted planes survive by choice of distinct heads or disjoint sets; earlier full head/core kill except deliberate leave already repaired. Extra aux owner labels not shared across row/col, but across-orientation omitted choices are all shared ordinary heads in (a,b), while in (c) only one orientation had leftovers, so no issue of coincident unavailable heads.
For arbitrary u, take prefix of this single ordered actual pure-mark list or append after saturation. Monotone nonzero rank opens in unrestricted physical parameters prove exact rank by ambient/raw upper. 

## 5. Source locks and scope

CP0845 Gitd50ae915ca18ebaa24239f72b8c7d557923d124a sourceSHAb3ab22cd3c7251bf831558f5bf0fac63adc820f8429d7895c44fbd5003fefca4 (independently audited ordinary ternary directed packing, classical Gardner Thm2.1 primary scan, true strip sums/reverse-line repair). New explicit disjoint-label seeds are full integer determinants; no new numerical case enumeration. CP0806 actual group rank splitting may consume this leaf, and weighted adjacent marked transfer uses it only when deletion/promoted counts also independently meet some actual rank gate. Other mixed aux counts outside theorem remain unresolved. No H3/Lean or all-AOP claim. Independent math audit requested.

