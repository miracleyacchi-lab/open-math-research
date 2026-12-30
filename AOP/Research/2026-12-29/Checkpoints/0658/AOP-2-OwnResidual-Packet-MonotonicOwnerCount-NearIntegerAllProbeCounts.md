# Own residual packet: exact owner-count monotonicity and near-integer all-probe family

30 December 2026 JST. PAPER corollary, no Lean. This consumes the actual isolated 3-core packet rank (one-probe Loewner pole and h=qn+1 Cauchy packing). It improves packet arithmetic without new fictitious matrix freedom. All selected owners share their previous t killed A directions, a−t=m+2, e=k−ρ−m≥0 as in exact reduction. Unequal previous advance counts and joint own+exterior rank remain distinct.

## 1. Monotonicity in selected own packet count at fixed q

Fix the literal 3-core model with k actual/virtual labels x_i,b_i, chosen Q basis rows a_j, outside W radials, and q genuine A probe factors. The selected owner subset h determines only which columns T_i remain as variables (each B row in Q with diagonal zero); a label outside selected packet instead contributes its already existing virtual x_i⊗b_i radial in the chosen columns. Thus changing selected owner subset by one preserves the fixed radial constraints and physical line coefficients, and simply adds/removes that owner's e-dimensional coefficient block. Outside-label count adjusts exactly k−h virtual labels; total p original labels unchanged. The extra C coefficients on added/removed columns are independently free, so can retain all previous coefficients.

If the rank is full column at selected h0 (h0 e≤qk), restricting to any subset h≤h0 preserves injectivity and gives exact expected rank. If rank is full row at h1 (h1 e≥qk), adding any selected columns from the virtual labels preserves the full row rank and gives exact expected rank for h≥h1 (up to k). Every construction remains a valid physical rank witness at that packet size, with common earlier killed directions assumed by local packet setup. By relabeling any chosen subset can be the consecutive selected indices. Thus if expected rank is known at floor(qk/e) and ceil(qk/e) within 0..k, it holds at EVERY h≤k at this fixed q. If the threshold outside 0..k just use the corresponding trivial endpoint. This is not monotonicity of global pure tensor rank in arbitrary dimensions.

## 2. Near-integer ratio at any q in exact short margin

Assume e>0 and write k/e = d0+δ, d0 positive integer, 0≤δ<1. Fix integer q≥1 with

    q δ ≤ 1,
    q d0 + 1 ≤ min(e+1,k).                           (G)

(The bound h0≤e+1 suffices instead if qδ=0, as below.)

For h0=q d0, split the selected last columns into q disjoint supported groups of d0 owners. Each group has d0 e≤k and d0≤e+1, so actual one-probe theorem gives column-full for that group. The common physical rank opens meet at the same original factor tuple (each support independently witnessable, previous shared killed directions compatible), and conormal variables split by column. One actual probe per support proves column-full at h0 using q probes.

For h1=q d0+1, if q≥1 the audited arbitrary-probe unit remainder packet theorem applies (n=d0,h1=qn+1≤e+1), giving expected rank there. Because h1≥q k/e by qδ≤1, this is row-full. Since threshold lies between h0,h1 including equality, the literal monotonicity of §1 gives expected rank at this q for EVERY selected h≤k. When δ=0, h0 itself perfect gives both directions, so h1 unnecessary. q=0 trivially rank0.

This genuinely fills the owner remainder gap for a nearby slope whenever the probe count q is not too large relative to fractional distance δ; it does not assume arbitrary mixed packets have same sign.

## 3. Exact all-h and all-q for a useful rational family

Let d0,m' positive integers, d0≥2, K≥d0+1 with K≡1 mod d0. Suppose the actual 3-core residual packet parameters obey

    k=d0 m' K,  e=m'(K−1).

Then k/e=d0+d0/(K−1), and q_*=(K−1)/d0 is positive integer. For every q≤q_*, conditions §2 hold since qδ≤1 and q d0+1≤K≤e+1≤k. Thus actual expected rank at all selected h≤k and every q≤q_*. In particular h=K, q=q_* is a PERFECT packet:

    K e = q_* k.

For arbitrary selected owner count h≤k, partition it into groups of size K plus one remainder H<K. Every size-K supported group has a true perfect rank witness with q_* probes. The remainder's adjacent critical probe counts floor(H e/k),ceil(H e/k) are both ≤q_*, hence covered by §2; if H=0 no remainder. Common original physical factor rank opens for these disjoint supported groups meet (each can use all other original radial labels as virtual/outside, and same earlier common A quotient), and their actual conormal variables are direct by last column. Perfect groups plus remainder thus attain both exact adjacent critical counts for full h. Take subset of lower independent probe witness for all smaller q, and add probes to upper full witness for all larger q. Consequently the isolated packet has expected rank min(h e,qk) for EVERY h≤k and q≥0 in this family.

This is stronger than the previous equal-gap divisibility k/(2e) integer: here k/e is noninteger d0+d0/(K−1), with variable denominator approaching d0. It still concerns actual isolated equal-advance own packets. A large original owner set can itself be partitioned into K-sized supports (each ≤k) and count-perfect remainder by the same reasoning if ALL relevant columns have the common t advances and actual residual e. We do not infer that condition for arbitrary prior cycle remainders or arbitrary full local format.
