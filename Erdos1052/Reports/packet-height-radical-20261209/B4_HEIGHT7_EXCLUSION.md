# No 7-height nonbase five packets when e=4v; arithmetic classification when e=2v

2026-12-09 JST. Status M (all-size paper implication of actual E and inherited packet and leaf bounds), C (independent exact rational regression), O (original H2 and Erdős 1052 OPEN). No newly kernel-checked Lean proof, original-problem submission, or global-priority claim.

## 1. Domain and inherited inputs

An actual squarefree-ordinary balance E satisfies

    (2^a+1)(5^e+1) product_{p in P}(p+1)
       =2^(a+1)5^e product_{p in P}p,

with P a finite set of distinct primes excluding 2 and 5. Assume 4|a and e=2^s v, v odd, s in {1,2} (literal high-dyadic assigned H2). Unique ordinary supply yields disjoint complete prime forests. For each d|v,d>1 let Q_d=Phi_(2d)(5^(2^s)), with forest C_d and dyadic mass H_d=sum_{p in C_d}v2(p+1). Put D=2^s phi(d) and f_d=Q_d/5^D. Earlier verified paper reports:

- `../five-packet-height-20261209/PROOF.md` proves H_d>=7, and `HEIGHT_GAP.md` proves H_d=7 or H_d>=12.
- In H_d=7, W_d-D=-3 exactly and thus F(C_d)=prod(1+1/p)=128/(125 f_d).
- `LOW_LEAF_FORCING.md` proves any H_d=7 packet contains at least one **genuine leaf** among 7,19,79, using a uniform all-words leaf grid and exact rational lower bounds.
- The five-source base forest for s=1 is 13 ->7; for s=2 it is 313 ->157 ->79. All sources/descendants are disjoint and no ordinary label is supplied twice.

## 2. Leaf 7 is impossible for ANY height-7 nonbase packet

The inherited all-size normalized Möbius estimate for b=2^s>=2 is

    23/24 < f_d < 24/23.

For H_d=7,

    F(C_d)=128/(125 f_d) < 128*24/(125*23)=3072/2875 <8/7.

Any forest containing leaf 7 has factor (7+1)/7=8/7 in its abundance product, which is strictly impossible. Hence no H_d=7 packet contains the leaf 7 for either s=1 or s=2. This conclusion does not depend on whether 7 is reserved by another source.

## 3. Leaf 19 is ALSO impossible when b=4

For b=4, the exact Möbius expression reads

    f_d=product_{t|d}(1+625^(-t))^mu(d/t).

Discard all factors of positive sign, and bound the remaining reciprocal factors by the product over *all* t>=1:

    f_d >= product_{t>=1}(1+625^(-t))^(-1)
         >= product_{t>=1}(1-625^(-t))
         >= 1-sum_{t>=1}625^(-t) = 623/624.

The inequality is in fact strict for finite d. Consequently,

    F(C_d) < (128/125)*(624/623)=79872/77875 <20/19.

If leaf 19 were in C_d, its single Euler factor would already be 20/19. Contradiction. Thus for b=4 no H_d=7 packet can contain 7 or 19. The leaf forcing theorem requires 7 or19 or79; however the b=4 base component 313 ->157 ->79 already owns 79. Unique ordinary supply excludes 79 from every nonbase C_d. Therefore

    **b=4, any nonbase d|v, d>1: H(C_d) >=12.**

This is stronger than the older at-most-two minimal-packet bound, and makes the earlier all-H7 b=4 subfamily **empty**, not merely small.

## 4. When b=2, any remaining H=7 packet must have odd squarefree radical parity

By the preceding proof and LOW_LEAF_FORCING, an H_d=7 packet for b=2 must contain leaf19 (the base 13->7 also reserves leaf7). Hence

    F(C_d) >= (19+1)/19 =20/19,
    f_d <= (128/125)*(19/20)=608/625.

If mu(d)=+1 then the t=1 Möbius factor contributes 26/25 and all other terms have odd t>=3. Using the elementary bound

    sum_{t>=3}25^(-t)=1/15000,

we get f_d >=(26/25)*(14999/15000)>608/625, contradiction. If mu(d)=0, the t=1 factor is absent and all nontrivial terms have t>=3, so f_d>=14999/15000>608/625, again impossible. Necessarily

    **b=2, H(C_d)=7 -> mu(d)=-1**, i.e. **d is squarefree with an odd number of distinct prime factors**, and leaf19 belongs to C_d.

Since 19 is a unique ordinary prime globally, there is at most one H_d=7 packet for b=2. Note that the numerical restriction does NOT exclude the remaining mu=-1 shape; full H2 remains open.

## 5. Full-source dyadic mass and cross-charge consequences

Under literal high-dyadic H2 let k=tau(v)-1>=1 be the number of nonbase five packets, with X binary-side total five-charge and Y total five-source dyadic mass. Source cancellation gives 1<5^X/2^Y<2, hence Y=floor(log_2(5^X)). The base packet heights are H_base=4 for e=2v and H_base=6 for e=4v. By the older height-gap theorem and §§2–4,

    **e=2v: Y >= 4+7+12(k-1)=12k-1**,
    **e=4v: Y >= 6+12k**.

Thus, e=4v with the minimum possible nonbase count k=1 already requires Y>=18 and consequently X>=8 (as 5^7<2^18<5^8). This improves the previous X>=6. For e=2v, k=1 gives X>=5, and k=2 gives Y>=23, X>=10. The inequalities hold with arbitrary true-root multiplicities, side factors, and total e, but they do NOT prove an absolute bound on X,e,a or leaf count.

An all-minimal configuration with *every* nonbase H=7 is possible under these **necessary arithmetic conditions only** in the b=2 case, where k=1,v=q an odd prime, X=5,Y=11. The inherited fixed-X five-exponent bound e<=5^X (X+floor(log_5(3X))) then gives e=2q<=18750. The b=4 all-H7 case is entirely excluded. Nothing here bounds the dyadic exponent a even in the surviving b=2 case.

## 6. Verification and source boundaries

`check_b4_exclusion.py` uses Python Fraction and elementary integer arithmetic for all rational inequalities and X/Y threshold comparisons. Its exact local checks are finite and do not prove all-size facts by enumeration. The all-size proof is §§2–5 with inputs in `LOW_LEAF_FORCING.md`, the previous `five-packet-height-20261209/PROOF.md` and `HEIGHT_GAP.md`, and the base packet intrinsic 13->7 / 313->157->79 trees. Classical context: Subbarao–Warren (1966) https://doi.org/10.4153/CMB-1966-018-4; Graham (1989) https://www.fq.math.ca/Scanned/27-5/graham.pdf. Current open problem: https://www.erdosproblems.com/1052. No official Lean checker success, closed structural children or exact H2 proof is claimed.
