# Selected a=49 leaf: adaptive capped compression audit

**Scope/status.** This is a paper audit of the selected raw leaf, through the
archived ACTUAL contact-flag, fractional-arm, balanced graph, and compressed
Hessian lemmas. It is not a machine verification of those geometric lemmas.
The source of the adaptive scalar calculation is the adjacent contributor's
a49 adaptive compression note. The previously checked conditional terminal
ActualPureLeaf146 is unchanged.

## Raw proper support

Write A=48, B=b-1, L=b+47, r=ceil(49bc/(L+c)), E=49b-r, D=c-L.
Then E<4L and 858<=b<=882. Write E+theta=49bL/(L+c), 0<=theta<1. Since
E+theta<E+1<=4L, one has D>41b/4-94 and c>45b/4-47>E. The actual conormal
support annihilates every marked radial by the third-arm Jacobian columns, so
p<=E<c. Thus the proper-support contact branch is sufficient. Full-support
movement (p=c), including its separately derived mixed-radical lemma, need
not be formalized to close this raw leaf. The proper-support identities
S=P^perp and B_i=S∩T_i, however, still need to be proved, not assumed for
arbitrary sections produced only by rank-maximization.

## Exact contact flag bounds

Use EXACT_CONTACT_FLAG §3 from the pinned exact-contact-flags packet, its
proper-support CONTACT_FLAG input, and the true symmetric generic incidence
stratum from LIFTS. Here p_Z=E-H, g=p_Z-w, and m+w+j=L with m>0,w>0. The
flag's δ satisfies δ≤K−2 and δ≤(K−2)m/B with K=ceil(E/B)≤5. Because
m+j=dim(B_i)≤H, g≤E−L. The first inequality therefore gives

  H≤Qm+[Lm+(E−L)δ]/D≤C Qm.

The second inequality gives

  (D+j+δ)p_Z≥(r−E−m)w+rj
              ≥(QD−m)(L−m)+j Q(L−m),

using r−E≥QD and r≥Q(D+L). Hence p_Z≥p0 Q(L−m), where one may take
p0=(1−η/Q)/(1+η(K−2)/L), η≥L/D. At η=21/200, C≤2071/2000,
p0≥19293/20000>24/25. In particular g≥G(L−m) for G=(24/25)Q−1. In the
transposed fractional-arm lemma, E/A lies between 1 and b, so its generic
construction remains legal: use rank factor 1−2/b≥1−2/49 to get
n₂/m≥1−C/[(1−2/49)(L/A)]>.94.

## Balanced graph model: the actual radial basis

For every balanced block of integer size B<u≤2B, put
Vblk=W0⊕U⊕V with dimensions 2B−u,u−B,u−B. Use the common second space
Y=⟨y0⟩⊕W0⊕Y1 with dim Y1=u−B. On its first two private coordinate rows,
kill y0 and map W0 identically; identify Y1 with U in row 1 and V in row 2.
Then row 1 and row 2 yield the planes W0⊕U and W0⊕V. Their joint kernel
has the radial generators e1⊗y0,e2⊗y0 and (e1−e2)⊗w for a W0 basis.

For each other test, use one private row ej whose map kills y0 with image V
and is the desired Tj:W0⊕U→V under the row-1 identification. It equals
f2 Dj, where Dj maps to Y1 and Dj|Y1 may be taken invertible with pairwise
distinct eigenvalues on a dense open (the restriction is an unrestricted
square block of Tj). Such Dj is diagonalizable: zero is semisimple by the
invertible Y1 block, and each nonzero eigenvalue is simple. Choose a full
eigenbasis including y0. This supplies the b radial basis elements
(ej−λ e2)⊗v, independent after projection to row ej. Replace the one
ej⊗y0 by (e1+ej)⊗y0 using the retained e1⊗y0. The test at e1+ej is
exactly graph(Tj) with kernel y0. No external unmarked pair tangents are
being used. Complete each block and kill unused rows by coordinate
radials; projection to private rows and then base-row kernel independent
generators proves the combined radials are independent and exactly r in
number.

For generic first two B-planes in dimension u, their intersection has
dimension 2B−u and an ambient automorphism puts them in the displayed
form. Every additional generic B-plane is on the graph chart transverse
to V; nonzero simple-spectrum constraints are generic there. Independent
choices for each block give all needed simultaneous generic Schubert
tests. For a fixed candidate dimension H, the property of existence of an
H-plane meeting all those actual arms in dimension at least M is closed
on the independent-radial quotient chart, by properness of the relative
Grassmannian. Thus only the marked radials and their arms need survive
the specialization: conormal/Hessian strata need not survive. Establishing
the closure and transfer in Lean is separate.

For d=ceil(E/(2B)) in {2,3}, use floor/ceil block sizes and k=floor(49/d)
rows per block. d*k≤49, k≥16. The block minimum ratio exceeds 333/250:
for d=2 use 3/2−1/857, and for d=3 the strict raw bound E>4B gives
4/3−1/857. All block ratios are at most 2. For h_i enlarging S∩Vblk so
Σh_i=H, Schubert incidence gives kM(u_i−B−h_i+M)≤h_i(u_i−h_i).
The dimension inequalities can be imposed simultaneously for all integer
h_i and M because the lists are finite. Divide by u_i² and lower kB/u_i
to 8 and u_i/B to 333/250. If the weakened bracket is negative, the
weakened inequality is automatic; otherwise its comparison is monotone.
Averaging with weights u_i/E, using concavity of v(1−v), proves the stated
(B) with v=H/E and x=M/B. The derivative argument in the adaptive note
then rigorously gives x≤.703 and y≤.719. The second affine test needs
the strict positive fixed endpoints, and .719 should not be rounded to
.72 in the first iteration.

## Old submersion and compressed incidence

The projected old pairs in A×B are generic: conditional on the selected
pair, the original remaining pair coordinates map dominantly to their
projective quotient factors, independently per label. This is sufficient
for the DUAL_SUBMERSION openness because that theorem excludes
annihilators uniformly for *all* full-spark coefficient lists at such
generic old pairs; unrelatedness to the actual contact planes is not
required. Here R=r−1≥45b−189 and 44(A+B−44)=44(b+3)≤R, so K_old≥45.
For e≤43 the signed gap of (3) is at least
48R−43·48(b−1)−3780≥96b−10788>0. The sufficient inequality for e=44
really fails at (49,858,9641): R=38434, K_old=45, signed gap −7456.
That does not indicate a tensor defect.

For the compressed application choose a *general* l-plane inside the same
genuine J_i, not an arbitrary l-plane. This is necessary for the projected
ranks min(n₁,l),min(n₂,l). The Grassmann bundle over a constant-rank
symmetric contact stratum permits this without requiring either
projection to be individually generic. The l-plane and corresponding
coefficient-plane chart may be chosen simultaneously on a common open:
the old permutation action fixes selected label i, the multi-rank
conditions are open on the irreducible Grassmann bundle, and a nonzero
e-minor for one old subset (from total row rank) gives one for each subset
by symmetry. It is not enough to invoke rank at a single specialized tuple.

The product subspace dimension is
T'=n₁'n₂'−binom(n₁'+n₂'−l,2). If its intersection with the independent old
radials has dimension ell, annihilation by Z_i gives d−T'+ell≥g. The
DUAL_SUBMERSION differential for the old projected pairs and coefficients is
surjective in the ambient auxiliary tensor space, so modding out by the
fixed recorded product subspace gives e(AB−T') independent equations.
At a generic point with l-plane held fixed its free incidence dimension is
at most l(L−l); recording smaller l-planes inside fixed J_i gives fiber
dimension at least l(m−l), and then choosing the coefficient e-plane
contributes e(ell−e). Consequently e(d−T'+ell)≤l(L−m),
hence eg≤l(L−m). This is a dimension argument on actual incidences, not
the verified local projected Hessian dimension alone.

The adaptive argument takes l=t=floor(43G)−1 when m≥t and l=m only after
showing m<t. In both cases e=floor(l/G)+1≤43. Since w>0 implies L−m>0,
the inequalities eG>l and g≥G(L−m) force T'≤H−m−j+floor(l/G).
The remainder of the scalar computation is sound: using n₁/m≥.07 and
n₂/m≥.94 at l=t contradicts the last inequality, and afterward the tighter
n₁/m≥.30 gives .2532 m²≤((26/25)Q−1+1/G)m and m≤14.
The zero-loss flag yields H/m≤Q+L/D<4.105<37/9. These imply the archived
h and M bounds. Still-open Lean components are the proper-support contact
identities and flag telescope, genuine balanced-model Schubert transfer,
and compressed dimension/submersion incidence, not new arithmetic or
pure-sample construction.
