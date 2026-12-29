# One-owner balanced-strip divisible seed in a single-vector active star

This is a precise structural seed, not a general owner-link theorem. It extends the slot-pairing argument when both complementary physical strips have uniform integer densities and their remaining first directions can be evenly allocated.

Let the active core be a single vector space W* of dimension M0=C+2, where the one owner W tangent spans all W*. Write d=C+1 and W*=C e0⊕V, dim V=d. Let A,B have dimensions n=a+1,m=b+1 with a,b≥1. The actual perfect mixed state has one own point and P−1 external B-direction fibers, Q−1 external A-direction fibers:
   M0 n m=P m+Q n+C.
Assume there are nonnegative integers r,s with
   P−1=(d−r)a,    Q−1=(d−s)b,
and r divisible by b, s divisible by a. This says the first and second residual strip dimensions admit their balanced allocation. Put k=r/b, l=s/a. The perfect count is equivalent to
   C−r−s=k+l.
Indeed expanding (P−1)m+(Q−1)n against the quotient after the own tangent gives (C−r−s)ab=r a+s b. We only use nonnegative k,l.

Under these exact hypotheses the actual mixed state is full. This theorem can be used inside an arbitrary physical W with owner star dimension C+2 if an already justified outside-coordinate allocation leaves these inclusive counts; external active W vectors then lift through the genuine dense star chart.

## 1. Own tangent and B-direction graph

Choose owner e0⊗a0⊗b0. The A complementary basis is a_i, i=1,...,a, B complementary basis b_j, j=1,...,b. Its actual tangent kills all W* at (a0,b0), e0 in every first cell (a_i,b0), and e0 in every second cell (a0,b_j). Thus remaining first blocks V for each i, second blocks V for each j, and interior blocks W* for every (i,j).

Choose V=U⊕R with dim R=r, dim U=d−r. Since C−r−s=k+l and s=a l,
   dim U=s+k+l+1 = 1+k+(a+1)l.
Give U a basis u0, k single coordinates u_1,...,u_k, and l groups of a+1 independent coordinates (u_{h,0},...,u_{h,a}). For each A row i and each U basis vector u, use one external B-fiber label u⊗(a_i+λ_{i,u}a0). This is exactly a(d−r)=P−1 labels. Choose their λ values so, within group h, the vector of diagonal coefficients λ_{i,u_{h,j}} for row i has value1 at j=i and 0 at every other group coordinate (including j=0), i=1,...,a. Other λ values arbitrary.

The b0 columns independently fill first U in every A row i. Each b_j column identifies last U in cell (i,j) with the negative second Λ_i U in slot j, where Λ_i is the specified diagonal map. After quotienting these independent B columns, the remaining coordinates are first R per i, second V per j, last (C e0⊕R) per (i,j).

## 2. Uniform A groups and rank

Choose any R basis v_1,...,v_r. Because r=b k, partition it into b groups of exactly k coordinates, one assigned to each B slot j. In each slot use the following d−s=r+1+k+l external A labels:
- one v⊗b_j for each of the r R basis vectors;
- for the k R directions assigned to this slot, the duplicate (v+u_h)⊗(b_j+b0), using its assigned single U coordinate u_h;
- one (e0+u0)⊗b_j;
- for each h=1,...,l, one (∑_{z=0}^{a} u_{h,z})⊗b_j.
There are b(d−s)=Q−1 labels, as required.

Their a0 columns span a second-slot subspace L_j with independent basis R, the k singles, u0, and the l group sums. Its dimension is d−s. For every row i, the a_i columns of the base R labels fill last R in cell(i,j). The duplicate labels, after subtracting those last directions, give their assigned first R directions in row i; their second contributions are multiples of the single coordinates already in L_j. The e0 label gives the last e0 in cell(i,j), with second term in L_j. Finally the h-th group-sum label at row i gives zero last component and the negative second class of u_{h,i}, after the graph identification. For i=1,...,a, these a classes form a basis of that group's second quotient, because the only relation from L_j on its a+1 coordinates is their sum. Hence every second residual dimension s=a l is filled. Each group is disjoint from the others, all interior cells are full, and across slots j the assigned first R groups partition all r directions in every A row. Thus all residual coordinates are filled exactly.

The W* vectors above are arbitrary true vectors in a single factor; all A/B vectors are actual. In a larger physical core, the coordinate owner star has the same tangent and arbitrary external projected vector parameters on its dense pure chart with nonzero e0 coefficient. The nonzero rank minor of this explicit witness intersects that dense open, so every external W label can be lifted to an actual pure vector if the outside blocks have been legitimately filled first. This is the same exact open-lifting argument as the width-two theorem.

The extra divisibility gates are essential to this proof: they allow the same Λ_i on every B slot and the exact partition of first R directions. For arbitrary residues, separate choices of Λ_i per slot are not physically available, and a new common rank argument is required. This is a restricted seed class only, no full AOP, Lean, or priority claim.
