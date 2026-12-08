# Terminal source suffixes: removal of the low-order escape

2026-12-09. Independent audit of the source-order argument and its combination with an existing certified pure-word sum. All notation below concerns actual exact E; no claim of fixed-e finiteness.

## 1. At most three cofactor periods

Let q be a true binary source prime, B=(2^a+1)/q, and remove an actual pure unary suffix of total height H, retaining an ordinary prime below it. Thus H<a. B=1 has no nonempty such suffix by the prior `terminal-ray-return-20261207` theorem.

For B>1 put L=ord_B(2)=2d. The prior source classification gives d|a and a/d odd. If d=a, H<a<L. If d<a, primality of q forces

    B=2^d+1,  q=Q_t(2^d),  Q_v(x)=(x^v+1)/(x+1),

where t=a/d is an odd prime. The canonical reverse word returns at each complete height L, and at height jL the retained label is Q_(t-2j)(2^d), provided that height is present. These endpoints cannot be skipped by a row.

If t>=11, one of t-2,t-4 is a composite multiple of 3, at least 9. Its quotient is composite, so H<2L. For t=7,5,3, the endpoint at respectively 3L,2L,L is Q_1=1, which is not an ordinary retained prime. Consequently, in EVERY case,

    H<3L.                                         (1)

This uses no H2 filter, no non-Wieferich condition, and no bound on e. The more precise H2 one-return theorem is prior work; (1) is a convenient conservative all-E consequence. It does not claim a virtual terminal 1 is prime.

## 2. A certified regular-window alphabet

Set sigma=7/25 and Q0=85085. The inherited certificate in `pure-alphabet-contraction-20261208/PROOF.md`, section 2, has 22275 valid residue states. It proves that from each valid state the sum of 2^(-sigma*g) over ALL finite regular upward pure height words of total height g, including the empty word, is at most 592726. Regular means odd heights and input/output residues avoiding 0,-1 modulo 5,7,11,13,17.

A length-k binary window in a regular word is either all zero or has the unique form

    0^u 1 [complete internal height word] 0^v,
    g=k-u-v-1.

Its internal height word is read upward, as in the certified automaton. In the ordinary binary expansion of the rational cycle, the heights appear in this upward order (the descending order is reversed). For each g the union over all valid starting states has at most 22275*592726*2^(sigma*g) words. Summing over u,v>=0 therefore bounds the number of possible binary k-windows by

    C0*2^(sigma*k),
    C0=1+22275*592726*2^(-sigma)/(1-2^(-sigma))^2 <2^39.

The last strict inequality is exact: the previously certified 2^(-sigma)<103/125 gives

    C0 < 1+22275*592726*12875/484 <2^39.

Define the integer U_k=2^(39+ceil(7k/25)). Thus fewer than U_k regular binary k-windows are possible. This is a consequence of the old all-length certificate, not a newly computed matrix or a finite-prime extrapolation.

## 3. Apply the window bound to the actual suffix

Throughout the suffix the exact positive state delta/B satisfies 0<delta<B, with h=v2(delta+B). Put k=ceil(log2 B). Then every row has h<=k.

Delete at most 21 rows: the first upward row; labels 3 or 2 modulo 3 and their pure parents (at most four); and for each ell=7,11,13,17, labels equal to 0 or -1 modulo ell and their pure parents (at most four per ell). These counts follow from ordinary primality and unique supply: a label 0 modulo ell equals ell, and at most one ordinary label supplies ell. The first upward row handles an arbitrary bottom input, in particular one congruent to -1 modulo 5. The remaining at most 22 contiguous segments are regular for the inherited automaton. Marked rows contribute at most 21k height.

If L>U_k, a regular segment of height >=U_k+k has U_k+1 length-k windows with distinct starting positions modulo L. Modular rotation and separation by 1/B>=2^(-k) make them distinct words, contrary to the preceding count. Thus each regular segment has height <=U_k+k-1. If L<=U_k, use (1) directly. Both cases give the unconditional explicit bound

    H <= 22 U_k+43k,     U_k=2^(39+ceil(7k/25)).    (2)

In particular H=O(B^(7/25)+log B), with an absolute effective constant. Unlike a first-return-only bound, (2) can be informative even when L=2a. No approximation or future unmatched endpoint occurs: the rational state is exact throughout this terminal source suffix.

For an entire pure unary true-root component with leaf 2^h-1, total component height A=h+H, and K=a-A>=1, the earlier elementary abundance argument gives h<=K+1 and B<=2^(K+1)-1. Hence k<=K+1, and (2) yields

    a <= 22*2^(39+ceil(7(K+1)/25))+45K+44.         (3)

This improves the asymptotic exponent in the prior cofactor/off-component-height bounds within this specific class. K remains unrestricted; (3) does not imply any e-only bound.

## 4. Overlap and verification boundaries

Source classification and canonical quotient returns are from `terminal-ray-return-20261207`, `fixed-e-exact-period-source-20261208`, and the earlier one-leaf periodic proof. Finite-window injection is inherited from `Research/2026-12-02/gap-automaton` and `support-cuts-20261204/PATH_PLATEAUS.md`. The latter gives a weaker exponent 1/3 for a different prime-sieve word language; the same source-return split removes its low-order obstruction too. The exponent 7/25 and constant 592726 are reused from the existing certified pure-word contraction, with no new matrix computation. The additional deduction is the unconditional terminal-source finite-window bound obtained by combining these inputs. Broader fixed-e/global completion and arbitrary branching suffixes remain unresolved.
