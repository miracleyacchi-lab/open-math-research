# Exact equitable three-axis high-cell roster via finite cyclic phases

2027-01-01. Broad symbolic integer prerequisite for the general actual protected-row theorem, no tensor rank or numerical search. The construction works for ANY three positive slab counts J,F,L and ANY prescribed integer H between 0 and N=JFL. It balances high counts simultaneously on *all* one-dimensional physical axis fibers.

## Theorem
For literal cells (j,f,b)∈[0,J)×[0,F)×[0,L), there is a subset of H cells with counts along every j-fiber in {floor(HJ/N),ceil(HJ/N)}, every f-fiber in {floor(HF/N),ceil(HF/N)}, every b-fiber in {floor(HL/N),ceil(HL/N)}.

## Explicit construction and proof
Let M=lcm(J,F,L), Q=N/M, p=H/N. Give each cell the phase
   s(j,f,b)=((M/J)j+(M/F)f+(M/L)b) mod M.
This is the finite abelian group homomorphism Z/J×Z/F×Z/L→Z/M sending generators to M/J,M/F,M/L. Their gcd is 1 by definition of lcm, so the map is onto. Every residue has exactly Q preimages (cosets of the kernel).
Take all cells with s<q=floor(H/Q), and exactly r=H−qQ cells with s=q if r>0 (lex order or any selection). If H=N take all; if H=0 take none. Exact count H.

Fix one literal axis fiber of length n∈{J,F,L}. Its phases run over n distinct equally spaced residues, gap M/n, in some translated subgroup of Z/M. The count of such points in any half-open interval of fractional length l∈[0,1] is either floor(ln) or ceil(ln): scale by n, count equally spaced unit integers in half-open interval. (Wrap may be represented by a translated interval on R because each circular point is counted once in length≤n.)

If r=0, selected phases are s/M<p exactly, hence the desired conclusion. If r>0 then q/M<p<(q+1)/M. Any cell with s/M<q/M is selected; any selected cell has s/M<p. The first bounding interval has fiber minimum floor(qn/M)=floor(pn): no integer lies strictly between qn/M and pn because integer boundaries occur at multiples of n/M, and pn lies between consecutive such multiples. Upper bound from [0,p) is ceil(pn). Thus actual fiber count lies in the two desired integers regardless of tie handling. This includes integer pn: then p∈(1/n)Z⊂(1/M)Z, so r would be 0, already handled.

## Sound arithmetic consumer at actual critical ranks
For A=2J,B=2F,C=2L, choose ordinary roster rank R with 2N≤R≤3N, put H=R−2N, each high=3 and low=2. Let p=H/N. Then every high count along j,f,b is between the corresponding floors and ceilings. The earlier protected label proper-edge-color requirement follows if ceil(pJ),ceil(pF)≤k=D−A; no other restriction on b-axis count is needed for coloring.

Define lower and upper total fiber high bounds
   U=floor(pJ)+floor(pF)+floor(pL),
   V=ceil(pJ)+ceil(pF)+ceil(pL).
At a high cell its h+H_other equals sum of its three full high fiber counts minus2; at a low it equals their sum. Therefore the exact sufficient arithmetic inequalities
   2A+2B+2C−5D+2U−9 ≥ 0,
   2A+2B+2C−5D+2V−9 ≤ A−2,
   6D−2A−2B−2C−2V+6 ≥ 0
imply all the general protected-row theorem's K/δ local bounds. No exhaustive integer case filtering required. These sufficient inequalities are not necessary and do not hold uniformly across every aspect ratio. In particular only-short-first-factor asymptotic deficits can violate the upper K bound; then a different local allocation is needed. Constant/tiny boundary cases still need their precise arithmetic checks.

This solves general high-cell roster geometry prerequisites under explicit global floor/ceil inequalities; it does NOT supply colored mandatory/optional source-to-target Hall transport or same-sign slab counts. Cross-line sign repair remains necessary if some line has surplus while others have deficit at critical R. General local rank proof applies only when those separate true routing/sign requirements are satisfied. No unconditional balanced AOP claim.
