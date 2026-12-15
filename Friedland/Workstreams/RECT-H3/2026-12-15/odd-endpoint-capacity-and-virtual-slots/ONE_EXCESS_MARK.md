# One excess mark: every odd width h at least five, with no ambient slack

Combine the virtual-slot idea of the companion odd-width manuscript with the coordinate capacities of the endpoint lemma. This proof needs neither the incidence estimate nor the larger odd-width hypotheses. It also handles the square core A=d=K with no mixed cells.

**Theorem.** For odd h=2q+1≥5, K=h+1 and A,d≥K, take K generic full Segre tangents and T additional generic middle arms in A-by-h-by-d. Their span has codimension

    max(0, hAd−K(A+d+h−2)−hT)

for every T≥0. All choices are over C. We use the companion projected-products lemma and its joint open-rank interpretation, and the exact strip argument.

Normalize the K marked pairs to diagonal coordinate pairs. Write H for the dual middle space and λ_i in H* for the middle factors, any h independent. Each marked off-diagonal cell ij carries the two constraints λ_i,λ_j. We show that the entire marked core can be eliminated at exactly its scalar dimension divided by h. In fact K(K−1)=Kh and the required count is K(h−2).

Partition the labels into U,V, each of size q+1. Partition them a second time into J_1,J_2, each also of size q+1 and intersecting both U and V. Process the two ordered cross rectangles U-by-V and V-by-U separately, using the respective sets J=J_1 and J=J_2.

## Each rectangle leaves one scalar slot

On one rectangle let b=q+2. Assign each i in J its own forbidden coordinate from 1 through q+1 bijectively. Assign all i outside J the same forbidden coordinate b. For each edge ij take a generic row w_ij of length b supported off its two forbidden coordinates. At vertex i its q+1 incident rows span the full complement of its forbidden coordinate: any at most q rows have at least q allowed coordinates, and all q+1 rows together have q+1 since opposite labels have at least two different forbidden coordinates. Hall's condition yields a nonzero minor by coordinate specialization, simultaneously for all vertices by intersection of opens. The rows collectively span the entire b-space.

Use their matrix image as a test scalar kernel of dimension b. For an H-valued vector of b coefficients, the equations at i force every coefficient except the forbidden one to be killed by λ_i. Therefore coefficients 1 through q+1 are zero (each sees h independent labels). The last coefficient is arbitrary in the common kernel of λ_i for i in J. The surviving arrays thus have the form of one fixed nonzero scalar array times this coefficient, exactly one scalar slot with q+1 endpoint constraints. The rectangle costs (q+1)^2−b evaluations. The projection cap is 2q≥b.

## Both slots fit exactly into the remaining square blocks

The remaining scalar coordinates consist of Y=2q(q+1) internal directed cells and two slots. Product evaluations on them span their full dual: the two nonzero slot arrays have disjoint cross supports, disjoint also from the internal coordinates. The differential rank at nonzero parameters is at least 2K−2 by the two connected internal bipartite graphs alone (each part has q+1≥3 labels). The same differential proof of the projected-products lemma thus applies at scalar kernel dimension B=K≤2K−3.

Assign each label i the single forbidden coordinate i in a B-space. Every internal directed cell ij gets a generic row supported outside i,j. Each slot gets a generic row supported outside its own set J. At vertex i there are 2q internal rows and one slot row. For Hall's condition, up to three rows have a union of size at least three (each slot allows q+1≥3 coordinates, each internal row K−2≥4). Any larger selection has at least three internal rows, hence two different neighbors because each pair is used only twice. The union then contains every coordinate other than i. So the incident rows span the complement of i, simultaneously by minors. Again every coefficient sees h independent labels and vanishes.

This stage costs Y+2−K evaluations. Total:

    2((q+1)^2−(q+2)) + 2q(q+1)+2−K = K(h−2).

The second-stage test is replaced by actual product evaluations first, using the differential rank bound with the two fixed slot arrays. Keep those evaluations fixed. The full-rank condition is open in the two first-stage kernels jointly, so replace each by an actual product kernel using density on the corresponding rectangle. No claim is needed that a generic rectangle in isolation retains a single scalar slot.

## All evaluation counts

The corner costs exactly (A−K)(d−K) coordinate evaluations. The core above costs exactly K(h−2). This leaves just the mixed strips. On a source block of l≤h mixed indices there are lK scalar cells, one label per cell. For b equal to either floor(lK/h) or ceil(lK/h), assign the lK cells in cyclic label order to consecutive groups of h with a possible last shorter group. For floor, omit the last short group. The indicator kernel has independent generators and leaves precisely max(0,bh−lK) dimensions because within each group the labels are distinct. Use lK−b evaluations: the scalar projection cap holds since b≤K≤K+l−2 when l≥2; for l=1 every scalar evaluation is a product. These evaluations are genuine: put the same marked coordinates in the two factors, and set the selected unmarked coordinates to the l source variables. Core and corner already vanish. Divide the mixed indices into h-blocks and a single remainder. Thus at floor and ceiling of total conormal dimension over h we attain full row rank and injectivity respectively. Deleting or appending evaluations gives every T.

This local theorem is not a proof for all global formats. No Lean or official checker verification is asserted.
