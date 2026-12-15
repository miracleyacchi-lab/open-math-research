# P8 and Gale: exact three-output interpolation beyond independent marks

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Partial paper theorem with finite exact proof bases over GF(1009); no Lean or official acceptance. Research base 963f760c933b100ebaf400fa05ec6a0b26e84ac1.

**Theorem.** For every 4≤A≤K≤min(B,2A−1), take K full affine Segre tangents in dimensions A,B,3 and T≥0 extra genuine third arms (one shared first/second pair per arm). Their generic corank is exactly

    max(0,3AB−K(A+B+1)−3T).

Thus for a block of output width 3 the numerical budget is sufficient even when there are more full points than an independent first-axis frame can hold. We use [the earlier width-three result](../../2026-12-14/optimal-three-slice-blocks/PROOF.md) only for the separate 3≤K<A application below, not in proving this theorem.

## 1. Column packets

Use the K middle vectors e_i, possible since K≤B. Write x_i∈C^A, z_i∈C^3. A conormal is a collection of matrices F_j of size A by 3. The middle variations give x_i^T F_j z_i=0 for all i,j. Each marked column j≤K additionally has F_j z_j=0 and x_j^T F_j=0. Hence an unmarked column has dimension 3A−K and a marked one 2A−K−1 generically: quotient by the marked row and third direction, then impose the other K−1 generic scalar cuts in dimensions A−1 by 2. One genuine extra arm with factors u,v evaluates to the vector Σ_j v_j u^T F_j.

We prove optimal evaluation rank on the following subsets of columns, called packets:
* three unmarked columns;
* b=3,4 or 5 marked columns and v=0,1 or 2 unmarked columns.

Their dimensions are D=b(2A−K−1)+v(3A−K), with b=0,v=3 for the first type. The claim is that actual arms attain rank min(3T,D) for every T. Equivalently one can achieve both the lower and upper adjacent integer counts floor(D/3), ceil(D/3) with maximal rank. In checking one packet we may relabel so its b marks are the first b.

## 2. Uniform induction

For A=4,5,6 and K between max(A,b) and 2A−1 use the finite certificates of §3. Also include A=K=7,b=5. For A≥7, except that base, make either of these reductions:
* if K−A≥3 and K−6≥b remove three rows and six marks;
* if 2A−K≥4 and K−3≥b remove three rows and three marks.

One is always available. For A≥8, K−A≤2 permits the second since K≥8 and 2A−K≥6. Otherwise K≥A+3, so K≥11 and the first works. For A=7, K=7,8,9 uses the second except the stated base, K=10 can use the second (2A−K=4), and K≥11 uses the first. Both respect the inductive range and leave every marked column in the packet among the retained labels.

To reverse the reduction, extend the retained first factors by zero on the last three rows. Use the removed labels exclusively on those three rows. The linear system splits into old rows and new rows, since the packet's marked labels are among the retained ones. In the six-label step put two labels on each new coordinate with two generic third directions. Every marked column on the three new rows vanishes: the two directions in a row and the column's marked direction span three dimensions. On each unmarked column there is one free line per new row. Those three lines are generically independent, and a single actual arm supported on that column and with nonzero entries on the three rows fills all three conditions.

In the three-label step, put one label on each of the three new rows, or take three independent first vectors there. For b marked columns this leaves a 3 by b rectangle with one annihilated direction on each row and another on each column, of dimension 3b. For b∈{3,4,5}, exactly b genuine arms suffice by §3. The b=0 rectangle is empty. Each unmarked column has dimension six and is killed by two genuine arms by §3. All new-row costs are exact multiples of three in scalar dimension. These assertions concern nonempty minor opens of the shared third factors, compatible with the old packet rank condition by irreducibility; the removed labels are not any of this packet's marked columns. Arms supported on the new rows test only the new unknowns. Thus there is no rounding loss, including when T is below or above the threshold. This proves the induction. The special row support is used for one packet only; it establishes a nonzero minor on the unrestricted parameter space.

## 3. Exact finite certificates

Run "python3 packets.py" (standard library), or independently "python3 nullcheck.py" (NumPy). There are 155 cases, including the five auxiliary packets of §2. In a test tuple (a,k,b,m,v), k labels impose the common scalar cuts on b+v columns; the first b columns have a third-direction cut each. Of these, m share the corresponding first m labels and have the corresponding full first-factor row cut too. The other b−m use fresh directions. Thus the predicted residual is

    3a(b+v)−k(b+v)−ab−m.

The primary packets have m=b; the three auxiliary rectangles use (3,3,b,0,0), b=3,4,5. The two unmarked one-column tests use (3,k,0,0,1), k=3,6 (the six-label lift above also has a direct proof). Exact modular elimination on the full equations certifies the rank before evaluations and at every prefix up to the rounded-up count. All use LCG seed 20261215 except (6,6,0,0,3) which uses 20261216. The independent script first eliminates each column separately and then restricts the evaluations to their nullspaces, checking both adjacent counts. Modulo a prime a nonzero integer minor implies nonvanishing over C. These finite cases prove base and step lemmas, not a sweep extrapolated to general dimensions.



## 4. Assemble and obtain actual Gale capacity

Partition the marked columns into triples and a single group of size 3,4 or 5. Put the unmarked columns in triples, adjoining the final zero, one or two to that single group. Except for this one packet, each packet has dimension divisible by three. Supports may be confined to a single packet using the middle-vector entries of an arm. Packet opens intersect on the same irreducible space of first/third factors and arm factors. Thus the exact rank holds on all columns together. The total base dimension is 3AB−K(A+B+1); the parameter count proves optimality.

For H3 let L=a+b−2, E=ab−r and assign K labels to an output block of width three with B=b,A=a, T=r−K. Whenever 3≤K≤min(b,2a−1) and KL≥3E, the block is admissible by this theorem or the cited 3≤K<a theorem. On the common W this is equivalent to a block Gale injection on K labels with K−3 rows; the block uses fixed third factors spanning C^3, achievable by intersecting the full-rank open. Hence its Gale cokernel is exactly KL−3E. At KL=3E it is a genuine isomorphism with zero unused capacity, without invoking any arbitrary-kernel repair. For 3|c and cK/3≤r, take c/3 disjoint such blocks. Unassigned labels contribute their actual third arms in every block and can be added as full points. The usual common-open and integer-grid interpolation proves the original H3 statement, so a full-row-rank Gale matrix exists. No claim is made that a positive local cokernel can repair arbitrary outside kernels.

In particular **every strict H3 format with 3r/c an integer and 3|c is covered**. Indeed K=3r/c satisfies KL≥3E, K≥3 since c≤ab−L. Since abc/(L+c)<ac/2 and ac/6>1, K<2a. Also K≤b: the gap
    (b+1)c/3−abc/(L+c) = (c/3)(b+1−3ab/(L+c))
is >1. For 2a≤b+c−2 this follows from the parenthesis being at least 1 and c≥5. Otherwise a=b,c=a+1 and it equals (a+1)(2a−1)/(3(3a−1))>1 for a≥4. Thus every reduced denominator-three ratio r/c works.

In particular the previous uneven benchmark (a,b,c)=(t,(t+1)^2,2t²+1) for t≡1 mod 3, t≥4, with r=(t+1)c/3, is now covered: K=t+1, 3|c. No axis divides r in this family. This does not establish arbitrary P8, P9 or the unrestricted mixed-transfer assertion.
