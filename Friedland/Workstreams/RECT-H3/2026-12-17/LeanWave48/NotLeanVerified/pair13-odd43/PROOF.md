# One odd thirteen-row entrance and the full a≥13 sharp-fee branch

**Status M+C, not Lean.** The finite input is fully enumerated and checked
in `pair13seed43.json` / `pair13_check43.py`. The arguments below transport
it to all odd widths q≥41, then to actual integer-grid tangents at the
official ceiling in the stated regions. No infinite search is used.

## 1. What the finite certificate checks

Work at Q₀=37 with thirteen rows: paired rows P₀,Q₀,P₁,Q₁ and nine
extra rows E₀={13,15,18,19,21,23,24,25,27}. Their colors are A(Pᵢ)=−i,
A(Qᵢ)=1−i, A(e)=e. Define D=E₀∪{1,36}, K=ℤ/37\D, with |K|=26.
Two fixed seam labels are l=5 and r=32. Both adjacent neighbors of each
seam, the seams themselves, and 0,2,−2 belong to K. In E₀×K the data
mark exactly 48 free slots F; all other cells carry middle-factor arms.
For each free start k and i=0,1, neither k nor x=(e+k+i) mod 37 is a
seam and, writing ρ(u)=[u≥l]+[u≥r] on canonical residues,

    ρ(x)=ρ(k)+1−2 floor((e+k+i)/37).

Both coefficient arrays Vᵢ are 1 at l±1,l,r±1,r; all Xᵢₑ,Vᵢ,Zᵢ are
nonzero integers in {1,2,4,8}. Every e lies strictly between the two
seams. Only these fixed-axis seam conditions are used; no row-insertion
invariant, minimum first-axis assumption of 25, or even-width seed is
needed.

The checker constructs the ordinary 46×48 matrix from the actual
derivative formulas in §2 including both corners. It verifies rank 46
and two explicitly independent kernel vectors (distinct free coordinates
whose values are 1 and 0). For every mode H it checks the determinant
of the response pair (U(H), V*(H−2)) on this kernel, and also the 6
supplementary pairs (U(u),V*(v)) where

    (u,v)∈{(z,z),(z,z−1),(z+1,z)} at z=l and z=r.

All 43 determinants are nonzero in prime field F₆₅₅₃₇. For every pair,
its two rows together with the 46 ordinary rows therefore form an
invertible 48×48 matrix. The rational coefficients have denominators
products of the displayed powers of two, so reduction modulo 65537 is
well-defined. Nonzero determinant after reduction proves nonzero
determinant of the rational matrix, hence of its complex image. This
does **not** lift modular kernel vectors to complex ones.

## 2. Equations are actual tangent derivatives

For a width q as above use primitive q-th root ω. For i=0,1 construct q
rank-one labels indexed by n∈ℤ/q with factors

    xᵢ(r)ω^(n A(r)), vᵢ(d)ω^(nd), Zᵢ(k)ω^(nk).

Here xᵢ equals 1 on Pᵢ,Qᵢ, 0 on the other pair, and Xᵢₑ on extra rows.
Add two stationary coordinate labels (P₀,0,2) and (Q₁,2,−2), and the
coordinate middle arms at blocked extras. For any dual tensor and mode H
let f(r,k)=T(r,H−A(r)−k,k). The first-, last-, and middle-factor
derivatives of the rotating labels followed by the respective Fourier
inversions give

    Σ_k f(r,k) vᵢ(H−A(r)−k) Zᵢ(k)=0,
    Σ_r f(r,k) xᵢ(r) vᵢ(H−A(r)−k)=0,
    Σ_{A(r)+k=d} f(r,k) xᵢ(r) Zᵢ(k)=0.

A single-mode test sets vᵢ(d)=Vᵢ(H−d), so every coefficient is nonzero
where used. Put g(e,k)=f(e,k) on free extras and zero elsewhere. Define
Gᵢ(e,k)=g(e,k)XᵢₑZᵢ(k)Vᵢ(e+k), and

    Bᵢ(h)=Σ_{e,k} Gᵢ(e,k) [(h−k) mod q < e+i].

Multiply f(Pᵢ,h), f(Qᵢ,h) by their respective nonzero weights
Zᵢ(h)Vᵢ(h−i) and Zᵢ(h)Vᵢ(h−i+1), and extend the resulting P′ᵢ,Q′ᵢ
by 0 on D. The last- and middle-factor derivative equations give

    P′ᵢ(h)+Q′ᵢ(h)=−Σ_e Gᵢ(e,h),
    P′ᵢ(h)+Q′ᵢ(h−1)=−Σ_{e+k+i=h} Gᵢ(e,k).

Taking their difference shows Q′ᵢ+Bᵢ is constant because successive
increments of the cyclic interval indicator are its start minus end.
The first-factor equation on Qᵢ for i says Σ_h Q′ᵢ(h)=0. Also
Σ_h Bᵢ(h)=Σ_e(e+i)Σ_k Gᵢ(e,k)=0 by the extra-row equations. Thus
Q′ᵢ=−Bᵢ and P′ᵢ(h)=Bᵢ(h)−Σ_e Gᵢ(e,h). In particular all values on
paired rows are recovered from g.

The ordinary rows on g are, for each i, the nine extra-row sums
Σ_kGᵢ(e,k), the eleven gap rows Bᵢ(h) for h∈D, and the two first-factor
equations on Pᵢ,Qᵢ against owner 1−i, plus both stationary middle
corners f(P₀,2)=f(Q₁,−2)=0. This gives 2(9+11+2)+2=46 rows. The checker
uses exactly these rows with nonzero signs/scalings as described in code.

Define U(h)=f(P₀,h) when h∈K, except U(2)=f(Q₁,2). Define
V*(h)=f(Q₁,h) when h∈K, except V*(−2)=f(P₀,−2). When h∈D its
color row r is unique; use U(h)=f(r,−2) and V*(h)=f(r,2).
The remaining stationary derivatives give U(H)=0 and V*(H−2)=0:
last-factor variations read the regular K entries, first-factor
variations read the D entries and the two exceptions (using the two
zero-colored rows). No independence of the two rows separately is
assumed. If the augmented matrix for that pair is injective, then g=0
and P′ᵢ,Q′ᵢ=0, hence the entire annihilator in mode H vanishes.

All q mode tests are witnesses in **one** polynomial parameter space for
the rotating labels, with the coordinate arms and stationary labels
fixed. Each test, though using vᵢ(d)=Vᵢ(H−d) at its own specialization,
exhibits a nonzero minor of the same shared variables. The finite product
of these nonzero polynomials is nonzero over ℂ, so there exists one
configuration for which all modes pass. No separately chosen tangent
labels are joined merely on the strength of dimension counts.

## 3. Fixed-axis widening for every odd q≥41

Write q=37+2T, T≥2. Insert T new residues immediately before each seam.
Carry each old position by ψ(h)=h+Tρ(h); the new gaps are now ψ(D).
All new labels are in K, none a free start, so the free slot count is
still 48 and the number of blocked arms increases by 18T. Every extra
color moves from e to e+T; colors −1,0,1 represent the same signed
labels. The seam equality in §1 shows that the residue e+k+i is moved
to the corresponding interval endpoint after insertion: the number of
wraps is preserved, and the new length is exactly e+i+T<q. Old mode
memberships remain unchanged under ψ. Every new residue in a seam
block has the same indicator as the old seam, since no start or end
lies at that seam. The equality for i=0 also preserves all extra
weights Vᵢ evaluated at e+k on free slots.

Carry the old X,V,Z weights to the corresponding old positions. Put
Vᵢ=1 on the newly inserted positions. Within either new T-block, at its
local position d, put Zᵢ=ξ^(i d) for a primitive T-th root ξ. For paired
rows, Vᵢ(k−i+b) for b∈{0,1} is still copied at old positions, even
next to either seam, because of the constant 1 collars in §1. It is 1
throughout each new block, including any read of its old immediate
neighbor. Recovered P′ᵢ,Q′ᵢ have constant values inside a new block and
no start term there. Each ordinary cross row on paired rows receives
this constant times the sum of Z_{1−i}/Zᵢ across that block, which is
Σ_{d=0}^{T−1}ξ^{(1−2i)d}=0 since T≥2. All old cross sums, the extra-row
sums, gap equations and the two corners are unchanged. Thus restriction
on g identifies the new ordinary system with the old one.

For a new position the response U or V* is a nonzero scalar times its
old seam response (neither exceptional stationary site is in a new
block). Collapse each T-block and the old image of its seam to the old
seam. The pair H,H−2 either collapses to an old difference-two pair,
or to (z,z), (z,z−1), or (z+1,z) at just one seam. The seam positions
are distance ≥10 in both cyclic directions, so a gap of two cannot
meet both seam blocks. Thus every new pair is covered by exactly the
verified mode or supplemental cases. Here ψ(2)=2 and ψ(−2)=q−2, so
neither corner nor the signed shifts of the stationary labels has
changed. Section 2 now proves actual spanning for the rotating labels.

For clarity, the number of newly blocked arms is **9·2T=18T**. For
arbitrary odd q≥41 we have W=q−11, p=2q+2, and

    y=9W−48=13W−2p.

Then `(13q−p)W=p·11+q(p+y)` because W+11=q. We have therefore proved
`Scaled 13 q (2*q+2) 1 (q−11)` for every odd q≥41. The q=37 seed itself
is also an actual complex construction; q=39 is not claimed by this
widening argument, and no even q is claimed by it.

## 4. Global assembly at the unchanged official ceiling

Take strict original dimensions 13≤a≤b<c<(a−1)(b−1), s=a−2 and
L=b+s. Keep the official natural ceiling R=⌈abc/(L+c)⌉, so
E=ab−R. Suppose E=2L+δ, δ≥1, and the strict fee

    aδ(2s+δ) < (4−(a(2b−δ) mod 4))(2L+δ).

For δ≤2s+10 use the verified `Fleet.Plain.charged_grid` directly. For
the remaining case δ≥33, that strict fee gives 711δ<8L, so
65(δ+1)≤L. `Plain.width` and `Plain.length` give c≥130.
Let n=R−2c, well-defined without truncation since δ>0 and Ec≤RL imply
R>2c. `Invoice.charged` gives sδ≤2n. The ceiling also gives

    R+2s+δ=sb,   2c+n=R,   nL<(δ+1)c+L.

The last strict inequality is (R−1)(L+c)<abc after simplification.
Multiplying by 65 and cancelling L yields 65n<c+65. With
u=⌊n/2⌋, t=n mod 2, this gives `(u+t)65≤c`, since c≥130 and t≤1.
Writing h₂=⌊2L/δ⌋, h₁=⌊L/δ⌋, define the rounding cost
r′=u(2L mod δ)+t(L mod δ). Then

    2r′≤(n+t)(δ−1)≤(n+δ)(2s+δ).

`Many.hard_credit`, using the exact ceiling relations and sδ≤2n, gives
δc+r′≤nL. Substitution and cancellation give c≤u h₂+t h₁.
Since both h₁,h₂≥65, the sum interval of u widths in [65,h₂] and t in
[65,h₁] contains c. This is an ordinary integer interval sum, or the
verified `Many.distribute` and `Offset.batches` arithmetic.

For each unit width q we use the actual seven-row seed `Flow.line7`
and `Fleet.fitted`, with p=2q+1 and W=q−5. Its volume test is exactly
δq≤L. For each odd double width use the A=13 chart of §3, q≥65>41,
p=2q+2, W=q−11, with volume test δq≤2L. All price-eligible widths
satisfy q≤b because δ≥4 and 2L≤4b−4. Thus the second seed axis W≤b,
while 13≤a provides the first-axis hypothesis. All seed heights and
widths are ≥3 and q+p≤min(A,W)q. For an even double width q=2d, use
two known width-d unit charts (`d≥32`, δd≤L) and `Fits.add`. This gives
genuine `Fits` packets at the same exact R, not isolated feasibility
matrices. Adding with `Fits.add`, total charge is 2c+2u+t=R. `Fits.grid`
then closes the common-rank configuration as actual tangent span.

The grid terminal `grid_of_realized` preserves the dimensions and number of labels;
then `Target.grid_of_complex` / `BoundedGrid` give the official
integer box `Fin (2*(a*b*c)+1)` by the quadratic Jacobian interpolation.
The base point is chosen **before** the universal target tensor and all
its velocities. `Target.exact_iff_grid` identifies precisely these
strict-dimension statements with the official quantified target when
all branches are supplied; it is not claimed that the fee branch alone
proves arbitrary strict H3. Nothing here changes the ceiling, the
upper strict inequality, the grid, or any quantifier order.

## 5. Independent non-fee corollary at first axis 13

For a=13 and b≥64 with E=2L+2, no fee condition is needed. Here
L=b+11≥75, R=11L−145, and (R−1)L<(2L+3)c imply c>4L:
indeed R−1=11L−146≥9L and 9L>4(2L+3) at these L. Let n=R−2c.
The basic ceiling gives 2c≤nL, hence n≥9. Put u=⌊n/2⌋≥4. If c≤uL,
no unit packet is needed. Otherwise n is odd, use one width
h=⌊L/2⌋≥37 unit packet paid by `Flow.line7` and set c'=c−h≤uL.
In the first case let c'=c. In both cases c'>7L/2≥4·52.
For every 52≤q≤L a double packet is available: q odd uses §3 and
q−11≤b; q even uses two width-q/2 units, with q/2≥26. The intervals
[52x,Lx] for integers 4≤x≤u meet or are adjacent, since
x(L−52)≥4·23≥51. Their union contains c'. Write c' as x double widths
in [52,L] from its chosen interval. Their charges plus the possible
unit total at most 2c+n=R; `Fits.add/grid` prove actual GridSpan at the
same official rank. No parity or divisibility of a,b,c,R was assumed.

**Remaining:** formalization of §§1–4 in Lean, independent kernel replay,
the official checker, and non-fee regions not covered by §5 or other
established results. In particular these claims are not Lean PASSes.
