# Odd small-factor product: exact two-slice mixed transfer and eventual perfect-gap all ranks

Let W be a Segre tensor product of at least two small factors, each dimension odd>=3, M=dim W=2q+1, w=sum(d_i-1). This theorem does not assume an even product or binary factor in W. At gap delta=w-1, the pure format W tensor C^a tensor C^(a+w-1) has both critical ranks nondefective for every even a>=2 and for every odd a with b=a+w-1>=q+1. In particular every fixed odd W has eventual all-rank nondefectivity at this gap. Even-product perfect supply from GENERAL_EVEN_W_MARKER_PERFECT_TRANSFER.md is used only for W tensor C² at the explicit size-two A base. No claim for other gaps or full AOP, and no Lean run.

## 1. Exact two-new-slice perfect mixed transfer

Fix A of even dimension n>=2, B dimension b. Consider an actual mixed perfect state: r full tangent spaces, alpha A-fibers and beta B-fibers with independent full column span, and r+beta=M n/2. Enlarge B by two new coordinate directions b_1,b_2, hold r,beta fixed, add M A-fibers. This operation has an actual perfect mixed realization.

At zero, the old interior perfect span remains independent full. The old full new B derivatives and B-fiber extensions contribute to each new slice exactly the same r+beta=M n/2 actual W,A radial marks. To complete the two slices we need M new A-fibers, total M n columns, because new ambient dimension is 2M n and the old radial extensions supply M n columns. The following explicit actual marker/fiber configuration exhibits a nonzero full rank open for the new slices.

Partition A into n/2 coordinate pairs (a_1,a_2), separately in each pair. Choose three W coordinate pure words x,y,z differing only in one small factor (possible because its dimension>=3). Then x+y, x+y+z, x+2y+3z are pure W vectors. Partition all remaining M-3=2q-2 W coordinate words into sets S,T each of q-1 words, also writing S,T for their spans. Define q-dimensional pure spans
 L_1=span(S,x), L_2=span(S,y),
 U_1=span(T,z), U_2=span(T,x+y+z),
and w0=x+y, w*=x+2y+3z.
The M old radial marks over each A pair are the basis marks of L_1 tensor a_1, L_2 tensor a_2, plus w0 tensor(a_1+a_2); all actual and independent. They give exactly M n/2 old radial marks over all A.

Choose the new A-fibers as:
 q basis W marks of U_1 with new B label b_1;
 q basis W marks of U_2 with new B label b_2;
 one W mark w* with new B label b_1+b_2.
Every such fiber uses the entire A, and every mark is actual pure W,B.

For a given A pair, before the old extra w0 mark, L_1+U_i and L_2+U_i have dimension 2q=M-1, no intersection of the two constituent q-planes, and have normal covectors respectively
 i=1: ell_11=y*, ell_12=x*;
 i=2: ell_21=y*-z*, ell_22=x*-z*,
with zero coordinates on S and T. All their evaluations at w0 equal one. Thus the extra w0 tensor(a_1+a_2) mark adds one independent column to each B slice and leaves a one-dimensional quotient, with normal ell_i1 on the first A coordinate minus ell_i2 on the second. On those two remaining quotient rows, the shared new A-fiber w* tensor A tensor(b_1+b_2) induces on the two A coordinates the matrix
 [[2,-1],[-1,2]],
whose determinant is 3. This fills the two remaining quotient directions independently. The same argument is direct across A pairs. Therefore all columns in the two new slices are independent and full, for this explicit actual mark and new-fiber witness.

The old combined W,A labels (from full points and B-fibers) can vary freely in their actual product space; the above new-slice determinant defines a nonempty open in those labels and the new-fiber labels. The old perfect rank-open in its actual full/partial parameters is nonempty by hypothesis and does not constrain the independent new-fiber label choices. All these opens on the whole actual tuple intersect by irreducibility. At that tuple old interior and new slices are independent direct spans, proving the asserted mixed perfect transfer. Notice M is odd and the shared A-fiber is essential; treating the two new B slices separately with fractional fiber counts would not be a valid replacement.

## 2. Pure perfect rank at every even a

At a=2, the even small product W tensor C² has dim2M and projective-dimension sum w+1. The unconditional even-product perfect supply gives M actual full tangents in W tensor C² tensor C^(w+1), independent and full. This is the required exact block starting point.

For even a=2t, split A into t coordinate blocks of dimension 2. Put M actual full points in each, total M a/2. Each block receives alpha=M(t-1) A-directed fibers from all other full points (A directions toward this block, with their actual W,B labels). Start at the size-two perfect base of B dimension w+1, and apply section1 t-1 times: B gains 2(t-1), becoming a+w-1, and M fibers per step give exactly alpha. Thus each mixed block is perfect. Their ranks are nonempty opens in the full actual parent point tuple (outside W,B labels may be chosen freely) and all meet simultaneously. The global tangent column list is precisely the direct sum of these slice lists. Therefore the pure rank M a/2 is perfect, as the arithmetic N/D=M a/2 at b=a+w-1 shows; all ranks follow.

## 3. Odd a, eventual adjacent ranks

Let a=2t+1, t>=1, b=w+2t. Split A into t coordinate blocks of dimension 2 and one singleton. In every two-dimensional block place M full points, and at the singleton place q full points for the lower rank or q+1 for the upper rank. Totals are M t+q=floor(M a/2) and M t+q+1=ceil(M a/2), as required.

Each size-two block receives M(t-1)+q or M(t-1)+(q+1) A-fibers from the other points. Starting with size-two perfect B=w+1, use section1 t-1 times to arrive at b-1=w+2t-1 and alpha=M(t-1). This is exactly a mixed perfect state. Enlarge B by the final one coordinate:
- Lower child: add q A-fibers in the new slice. Old B extension marks count M in W tensor A2 dim2M. U of dimension q pure W marks gives U tensor A2 dim2q=M-1. Choose the M actual projected radial marks independent in the quotient of dimension M+1, possible because projected pure products span; this is nonempty open meeting old perfect rank. Thus the new slice has 2M-1 independent columns, codim1, and the child is independent.
- Upper child: add q+1 A-fibers in the new slice. Now U tensor A2 dim2(q+1)=M+1, its quotient dim M-1. The M actual radial marks can span this quotient on a nonempty open, meeting old perfect rank. Therefore the new slice and child fill. The extra column above ambient need not be independent. All labels used here are actual (choose coordinate U spans and generic actual old marks); no genericity of an arbitrary quotient is assumed.

In the singleton block, the child is W tensor B with r=q or q+1 actual full tangents and M t A-fibers, now just Mt pure radial lines. If b>=q+1, the q+1 pure child full tangents can be independent: choose q+1 actual W points each at a different B coordinate mark. At an active B coordinate, its own W tangent (dimension w+1) plus the q other W radials are independent generically since w+1+q<=M (q>=w). The inequality q>=w holds for product of at least two odd factors>=3: for a,b>=3, (ab-1)/2>=a+b-2, and remains true when multiplying further factors. At unused B coordinates the q+1 radials are independent. These are all true tangent columns; opens meet. Deletion supplies the q-point lower as well.

At singleton lower r=q, total count q(w+b)+Mt leaves residual w+t>=0 in ambient M b. Thus the Mt pure radial lines may be added independently. At singleton upper r=q+1, the same total exceeds ambient by w+t; pure radial additions fill after the independent q+1 child tangents. These are nonempty opens on the actual parent point parameters (radial labels from outside are arbitrary). All size-two mixed ranks and singleton ranks hold simultaneously by irreducibility, and their direct block spans are the actual parent tangent span. Hence both critical ranks have expected dimension for every odd a with b>=q+1. In particular this is an explicit eventual bound a>=q-w+2 for odd a>=3.

## Scope

This settles the odd-product perfect gap for every even width and all sufficiently large odd widths, with no restriction on the odd small dimensions or number of small factors. The remaining small odd widths (if any) and every other fixed gap for general odd W are separate obligations. The transfer only uses exact coordinate marks and a 2x2 determinant 3; it has no numerical search or unsubstantiated genericity.

## 4. Remove the odd-width lower bound in the dense odd-product regime

If q>=(w+1)(w+2)+1, the actual pure singleton rank q+1 is independent for every B dimension b>=w+2, not only b>=q+1. Indeed split B into b coordinate lines and distribute q+1 actual full W points as evenly as possible. Each slice count s_i<=s=ceil((q+1)/b). Blomenhofer-Casarotti, Invariant secant varieties, Corollary 3.5 and Theorem 4.8 (primary PDF https://ir.cwi.nl/pub/34766/34766.pdf#page=6), gives direct generic W tangents for s<=M/(w+1)-(w+1), M=2q+1. Under the stated bound,
s<=(q+1)/(w+1)+1<=M/(w+1)-(w+1),
and s<=(q+1)/(w+2)+1<=q/w.
The latter follows once 2q>=w²+3w. Thus each actual slice contains s_i independent W tangents plus q+1-s_i other radial lines, with total q+1+w s_i<=2q+1=M. Choose the pure radials independently; all slice nonempty opens in the same actual parameters meet. This supplies the singleton rank in section 3 for EVERY odd a>=3 because b=w+2t>=w+2. Accordingly the odd-product perfect-gap theorem holds at all widths a>=2 in this explicit dense regime. Dimension-one width a=1 is a separate pure W x B_w critical-rank issue.
