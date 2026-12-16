# Independent cross lifts by exclusion of rank-two bilinear forms

**M.** In the genuine setup of HIGHER §1 and THIRD §3 let $r$ be the number of pair labels, $w$ the codimension of the contact preimage in each marked projective pair tangent, and $k$ the number of recorded marks. Assume
$$
                     r\ge 2L,\qquad w\ge 2(k-1).
$$
Then there is **no shared-cell discount** in the incidence bound: use $\eta=1$ in HIGHER (1), or $z=0$ in THIRD (3), even when $L-w>b-k$ and $E>2(L-1)$. As usual the numerical incidence conclusion assumes the full-domain dominance of those statements; the independent-lift assertion itself does not. The rank-two calculation below concerns bilinear forms, not an assumption on the rank of the Gale obstruction.

The references at e4a9da0519249347ba7059daf27d2121e06b2634 under Friedland/Workstreams/RECT-H3/2026-12-16 are half-billion-and-middle-strips/FOLDED_CROSSES.md §3, five-rows-and-third-width/HIGHER.md §1 and first-gap-and-widthfree-third/{MARKED,THIRD}.md.

## 1. A two-arm lemma on the actual incidence

Work over $\mathbb C$. Write the general ordered pair marks as $x_i\otimes y_i$ in $X\otimes Y$ of format $a\times b$. No nonzero rank-at-most-two bilinear form vanishes at all $r$ pairs. Indeed, rank two in the projective matrix space has dimension $2(a+b-2)-1=2L-1$: factor through a two-space with two full-rank maps and divide by its four-dimensional change of basis and overall scale. The rank-one locus is smaller. For a fixed nonzero form, vanishing cuts a proper hypersurface in the product of projective spaces for each independently variable mark. The projective incidence dimension is thus at most the dimension of the ordered configuration space plus $2L-1-r$, strictly smaller than the latter dimension.

At the actual generic defect point let
$$
 D_i=(X/\langle x_i\rangle)\oplus(Y/\langle y_i\rangle),
 \qquad B_i\subset D_i,\qquad W_i=D_i/B_i,\qquad\dim W_i=w
$$
be the pre-quotient tangent domain, contact preimage and its quotient of FOLDED_CROSSES §3. Write $A_i:X\to W_i$, $C_i:Y\to W_i$ for its two arm maps. Their images span $W_i$. Put $h=k-1$.

We use only the same permutation symmetry of the genuine incidence as FOLDED_CROSSES. Explicitly the generic pair and third marks range over an irreducible open and a generic element of the actual constant-rank kernel varies in a vector bundle there. The resulting intrinsic contact spaces are equivariant under simultaneous permutations. Thus the two arm ranks are independent of the label $i$, and ranks for any one specified number of other labels are simultaneous generic ranks. In particular for a subset $J$ of $d$ other labels, the span of the $C_i y_j$, $j\in J$, modulo $\operatorname{im} A_i$ has dimension
$$
                   \min(d,w-\operatorname{rank} A_i).
$$
Indeed the whole list spans this quotient (the $y_j$ span $Y$ and $C_i y_i=0$); some subset attains the stated rank and hence every such subset does generically. The analogous statement holds with the arms interchanged. This does not presume independence for fixed externally chosen moving subspaces.

If one arm has rank less than $h$, the other arm on any $h$ other marks is independent modulo that first image, since $w\ge 2h$. This is the same choice of larger arm at every label.

Suppose now both ranks are at least $h$. At each $i$ we claim that the $2h$ vectors
$$
                    A_i x_j,\ C_i y_j\quad(j\in J)
$$
are independent for every set $J$ of $h$ other labels. It suffices by symmetry to find some such set. Grow an independent set of pairs greedily. If it stops after $d<h$ pairs, quotient $W_i$ by their $2d$-dimensional span $U$, leaving dimension at least two. Write $\bar A,\bar C$ for the induced maps. Then
$$
                 \bar A x_j\wedge\bar C y_j=0
$$
for every label $j$, including the already chosen labels and $i$. In coordinates each component is a bilinear form of rank at most two. Hence they vanish identically by the first paragraph. Since the two images together span a space of dimension at least two, one image is zero: otherwise fixing a nonzero vector of either image forces the other into its line and then both into that line.

Suppose for example $\operatorname{im} A_i\subset U$, and write $q=\operatorname{rank}A_i\ge h$. The simultaneous rank statement for the selected $d$ labels gives
$$
                       2d=q+\min(d,w-q).
$$
If the minimum is $d$ this forces $q=d<h$; otherwise it forces $w=2d<2h$. Both are impossible. The other case is identical. This proves the claim.

## 2. Directness, transfer and the moving annihilator

For the selected $k$ labels view the $D_i$ as subdomains of their joint coordinate domain $\mathcal D$ modulo the selected diagonal radials. In a dependence among the $B_i$ every private coordinate must vanish. At $i$ the remaining coordinates are linear combinations of the $h$ first-arm and $h$ second-arm crossings with the other selected labels. They map to zero in $W_i$. If both arm ranks are at least $h$, the preceding independence forces all these coefficients to vanish. Otherwise all coefficients in the same larger arm vanish at every label, by independence modulo the smaller arm. Each shared cell is a first-arm coordinate at one label and a second-arm coordinate at the other, so its remaining coefficient also vanishes. Thus $\sum B_i$ in $\mathcal D$ is direct **before** quotienting by the other radial products.

Directness is an open condition invariant under the allowed *single* automorphism of the joint domain preserving each $D_i$. No claim about preservation of the two individual arm ranks under such a change is needed. The independent-lift incidence count of FOLDED_CROSSES §3 therefore bounds the fibre of possible $Z$ over a general full record by
$$
                   p_Z(E-p_Z)-k(L-w)g.
$$
The actual motions of $Z$ at fixed pairs stay in the open of directness. By HIGHER §1 their differential rank is at least $\max(0,1+rw-cp_Z)$, including at full support. Comparing proves the assertion. In our upper-width application $a\ge13$, $b\ge a$, $c>L$ give $r>ab/2\ge 2L$.

**O.** This lemma imposes no restriction on the other incidence tests when $w<2(k-1)$. It does not alone give all-format dominance or a general proof of H3.
