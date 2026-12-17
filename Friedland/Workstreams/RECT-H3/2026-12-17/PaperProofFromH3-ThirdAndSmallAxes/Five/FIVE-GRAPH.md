# Five first rows: genuine test arms in one radial quotient

This is the geometric bridge in FIVE_ROW §§1–2 for the fixed-first-axis
lower endpoint, with particular application at a=5. It is distinct from
the finite-window MIX/REPEATED cases in FIVE. The bridge produces actual
selected pure second arms for the incidence bound; it does not select
new independent contact planes or rerun numerical certification.

Let a>=5, E=b+d, 1<=d and b>=3d+1. Set B=b-1, h=d+1, and
t_1=floor(b/h), t_2=floor((b-2d)/h). Write the middle space Y=W of
dimension b. We show that a generic list of t_1+t_2 B-planes of
an E-dimensional quotient is attained, up to identification of the
quotient, by specified radial labels among R=ab-E independent literal
rank-one pair products. “Generic” here permits intersection with any
given dense open condition on the list.

## 1. A three-row radial presentation

Use the three first-coordinate maps F_0,F_1,F_2 from Y to W+D
(dim D=d); F_0 is the inclusion. A batch of size t decomposes Y into
t scalar blocks and d blocks of lengths n_j with sum b-t. For batch
one take n_j>=t (possible since t(d+1)<=b); for batch two take
n_j>=t+1 (b-t>=d(t+2) by definition of t_2). In the scalar block
i set F_1=lambda_i F_0 with distinct lambda_i, F_2=0. Its kernel
has the two radial generators (e_1-lambda_i e_0) times its middle
line and e_2 times that line. In a block of length n, use domain
v_j, codomain w_1,...,w_(n+1) with w_1,...,w_n in W, and set
F_0v_j=w_j, F_1v_j=w_(j+1), F_2v_j=p_jw_j+q_jw_(j+1), with
consecutive p_j and consecutive q_j distinct.

The n independent radials (e_2-p_j e_0-q_j e_1) tensor v_j
eliminate the entire third row. For j<n use the additional radial
(e_2-p_j e_0-q_(j+1)e_1) tensor (alpha v_j+beta v_(j+1)), with
alpha(q_j-q_(j+1))+beta(p_(j+1)-p_j)=0; both coefficients can
be nonzero. After the third-row elimination these give independent
nonzero multiples of e_1 tensor v_j-e_0 tensor v_(j+1). Thus the
block's full kernel has an independent radial basis (dimension
2n-1). The map surjects and every selected scalar test label is
in that actual basis.

The image of the pure middle variations at scalar test i is the image
of F_1-lambda_i F_0. It has codimension h: its annihilator consists
of the scalar dual coordinate and one vector
(1,lambda_i,...,lambda_i^n) per rectangular block. On restricting
to W these annihilator planes remain h-dimensional and jointly direct
by Vandermonde on the first t coordinates of each rectangular
block. In batch two their sum, C_2, is also disjoint from the row
space of P_2=pi_D F_1 of this batch: restrict instead to the
first n-1 domain coordinates; those still suffice for
Vandermonde and kill the last-coordinate line from row P_2.

The automorphisms of W+D preserving W, paired with inverse
precomposition on Y along F_0, preserve F_0. They act transitively
on ordered tuples of h-planes with direct restrictions to W:
choose the GL(W) map on the direct sum of restrictions, then use
the shear D->W to set any prescribed D-covector lifts. The
row-space disjointness for batch two survives since priors and
restrictions transform by the same contragredient GL(W).
In particular each batch realizes a dense open of its indicated
test data, while allowing all changes of the raw radial basis
within the same 3-row presentation.

## 2. A common quotient obtained by d true mixed radials

Use the two constructions sharing e_0 and W, with private first
rows e_1,e_2 and e_3,e_4 and extra coordinates D_1,D_2. Before the
last gluing the target is W+D_1+D_2, and
F_1=(A_1,P_1,0), F_3=(A_2,0,P_2). The sum of the two kernels is
direct because a common element would be in the e_0 row with
F_0 injective. Its dimension 4b-2d is the full 5-row kernel dimension,
so its radial labels are a genuine independent kernel basis.
Any extra first rows map to zero and have all standard radials.

Prescribe the desired first full tuple on W+D_1 and the second
restricted tuple on W. On these free constructions we can assume

   C_2 + row(P_1) + row(P_2) is a direct sum.

Indeed C_2 and row(P_2) already are disjoint and
dim C_2 + 2d<=b. The independent GL(W) action of batch one puts
row(P_1) in general position relative to that sum. More precisely
the map from the two irreducible automorphism groups to the tuple
of first full planes and second restricted planes is dominant;
the displayed condition is a nonempty open of its source.
Its image remains dense. This is sufficient for the generic
joint assertion; we do not claim that row(P_1) is free conditional
on an arbitrary preassigned first tuple.

Fix J:D_2->D_1 invertible. We quotient by the graph
(v -> (Gv,Jv,v)), with the goal to achieve prescribed second
lifts after gluing. This leaves the first W+D_1 unchanged and
sends the second W+D_2 isomorphically to W+D_1 by
(w,v)->(w-Gv,-Jv). The pullback of a desired covector (zeta,theta)
is (zeta,-G^*zeta-J^*theta). Since the restrictions of the second
planes are direct, every desired set of lifts amounts to assigning
arbitrary values of the single map G^* on C_2.

For each v in a chosen basis of D_2 take a true pair product
(lambda e_0+e_1+e_3) tensor y_v. Its current quotient image is
((lambda I+A_1+A_2)y_v,P_1y_v,P_2y_v). The map y -> these three
components with the first tested only on C_2 is onto: take a
maximal minor whose highest power of lambda is the nonzero
minor for the stack (evaluation on C_2,P_1,P_2). This stack
has full rank by directness. Solve for first evaluation the
desired values, and the remaining two components Jv,v. Declare
Gv to be the actual first component; the d images are independent
by their third component and generate the required graph
exactly. Therefore the additional d true radials give the
kernel of the final map with no hidden rank relations, and the
number of independent chosen radial labels is exactly ab-E.
The first test arms remain unchanged, the second are carried
by the stated isomorphism, and all test images have dimension B.

## 3. Transfer to the generic actual contact problem

For a given H-plane and B-plane in dimension E, requiring
intersection >=M costs M(E-H-B+M) in B-plane dimension by the
incidence with an M-subspace of the H-plane (only nonautomatic
M are needed). For t_1+t_2 test planes, allow the H-plane to
vary at cost H(E-H). Thus if
    (t_1+t_2) M(E-H-B+M) > H(E-H)
then generic independent test planes admit no single such
H-plane. This conclusion is open: the condition that *there
exists* a common H-plane is a projective Grassmannian projection
of the closed simultaneous rank loci.

In the actual pair-marker space restrict to the open where the
R radial labels are independent and chosen pure second arm
dimensions are B. Trivialize the E-dimensional quotient locally.
The same incidence is closed on that open, independently of the
trivialization. The explicit radial presentation gives a point
in its complement. The raw marker space is irreducible, so the
complement also contains the generic actual marks. Crucially
the constructed point need not have generic values of J_i,
contact directions, ranks of mixed Hessians, or old labels:
only the failure of a closed incidence in the same arms is
transferred back. Under the generic-contact identities in
GRAPH_QUOTIENTS §2 we have H=E-p, M=dim(S intersect U_i) and
p-B+M>=s, hence the necessary inequality
    (t_1+t_2) M s <= (t_1+t_2) M(p-B+M) <= pH.
This is precisely the input to the lower-endpoint contradiction
of FIVE_ROW §3.

The backward chain is therefore: official literal fixed marks
<- nonzero maximal genuine Jacobian minor <- exclusion of a
generic defect <- this incidence bound plus the remaining
growth/contact estimates. The usual integer-polynomial minor
interpolation applies once there is full rank, not at this
auxiliary realization alone. Status M for the radial presentation,
joint test-arm realization and incidence handoff. This does not
itself settle old-code growth, other a=5 branches, the finite
MIX/REPEATED tests, or LEFT-to-Solve acceptance. No Lean, finite
computational evidence or repository updates.
