# Charge-weighted convolution for mixed prime rays (2026-12-13)

Paper-level partial theorem, not an official proof. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2 children; both e parities and 8|e sibling. Read official parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 on main. PR169273/42923 are merged reductions, not child closures.

## Mixed-radix theorem
Fix r>=1, integer s_i>=2, arbitrary sequences m_(i,j)=2^h o with h>=1 and positive odd o, j>=1. Put cumulative H_ij=sum h, O_ij=prod o, M_ij=2^H O, initial H=0,O=M=1; O_i(t)=O_ij at last completed marker H_ij<=t, O(t)=prod_i O_i(t). Define Z_i=s_i-sum_{j>=1}1/M_ij. Suppose Z=prod Z_i=P/Q rational (Q>0) and at least one ray has infinitely many m!=2.

Define c_i0=s_i-1; for H_prev<k<H_j let c_ik=1/O_prev; at k=H_j let c_ik=2(1/O_prev-1/O_j). Nonnegative, <=2 for k>0, denominator divides O_i(k). Set A_i(H)=sum_{1<=k<=H}c_ik, B_i(H)=sum over skipped heights weighted by 1/O_prev. Exact identities:
Z_i=sum c_ik 2^-k; A_i(H)=B_i(H)+2(1-1/O_i(H)).
Indeed sum (m_j-1)/M_j=1 by telescoping; (m_j-2)/M_j equals 1/O_prev times skipped-height geometric sum plus 2^(1-H_j)(1/O_prev-1/O_j). Thus even infinitely many charge-marker coefficients telescope.

Let C_n be convolution of c_i. Nonnegative, denom divides O(n), C_n<=C(n+1)^(r-1), C=prod max(2,s_i-1). Absolute convergence gives Z=sum C_n 2^-n. Support infinite by hypothesis and positive constant terms. T_m=2^m Z-sum_{n<=m} C_n 2^(m-n)>0, denominator divides Q O(m), so T_m>=1/(Q O(m)).
For 0<=a<=b<=H, sum tails and interchange nonnegative terms, using finite geometric sums:
(1/Q) sum_{m=a}^b 1/O(m) <= sum_{n=a+1}^H C_n + E(b,H),
E(b,H)=sum_{n>H} C_n 2^(b+1-n).
For b<=2H/3, E=O_{r,s}((H+1)^(r-1)2^(b-H))=o(1).
Take a=0,b=floor(H/2), and upper-bound truncated convolution by product of truncated masses:
**prod_i(s_i+1+B_i(H)) >= Q^-1 sum_{m<=H/2}1/O(m)-o(1).**
For the shell bound, a convolution tuple of total>a has some coordinate>floor(a/r); hence
Q^-1 sum_{m=a}^b 1/O(m) <= sum_i (A_i(H)-A_i(floor(a/r))) prod_{j!=i}(s_j-1+A_j(H)) + E(b,H).
No upper bound on charges, odd-factor alphabet, synchronization, or jump sizes.

Single-five O(t)=5^W(t). If W(t)<=alpha log_5(t+1)+O(1), 0<=alpha<1, global bound and AM-GM give sum B_i(H)>>H^((1-alpha)/r); alpha=1 gives >>(ln H)^(1/r). More generally divergence of sum 5^-W(m) forces some B_i(infty)=infty. If each h_i eventually 1, all B_i bounded, hence charge series must converge. For arbitrary W, monotonicity gives W(floor(H/2)) ln5+r ln(1+sum B_i(H))>=ln H-O(1). If all h<=D, B_i(H)<=(D-1)(K_i(H)+1), K_i counts completed nonunit steps, one unfinished step; for D>=2 the corresponding lower bounds apply to total K_i. These are not upper bounds.

## Actual forest application without bounded charge count
Ordinary exponent-one odd primes in a UPN have unique supplier; ordinary children of p are the ordinary prime divisors of p+1, all smaller. Partition into ascending paths choosing one child at each nonleaf. For L<=L0, sum_{p>B}1/p<=2L0/B for integer B>=3, since p_next-1>=2(p-1) and first p>B has p-1>=B.
On a hypothetical single-five a_j->infty sequence with L<=L0 thin by ordinary membership and e fixed or divergent. Uniform tail gives persistent ordinary abundance 2/(1+5^-e*) or 2 for divergent e. Finite persistent support impossible: these fixed components, including 5^e* if fixed, already contribute 2, but actual n has extra 2-component. Intrinsic child sets stabilize. Persistent forest has <=L0 leaves and <=L0 branches (each fixed vertex stable); every vertex descends to a leaf, whose unique upward parent path covers it. Delete finite initial core, finite components and branch points to obtain r<=L0 infinite disjoint unary rays. The actual persistent unary rows satisfy p_j=2^h5^w p_(j-1)-1, no charge-count cap.
For any such ray p_j/M_j=s-sum_{k<=j}1/M_k, abundance product telescopes to (s+1)/Z_i. Finite core and rational total abundance imply prod Z_i rational. Every prime ray has infinitely many m!=2: an eventual pure-2 path starting at q has later term 2^(q-1)(q-1)+1 divisible by q. Moreover r>=2 by the previously proved all-multiplier bounded-shadow lemma (terminal-denominator-uniform-20261209/PROOF.md section 3): rational Z_i gives y_j=M_j sum_{k>j}1/M_k in (0,1], common fixed denominator d, y_j=m_j y_(j-1)-1. Thus d y_j integer bounded shadows on the actual prime ray, contradicting the prior finite-ascent theorem for N>=max(d,s,2). Credit inherited one-ray irrationality; new result is weighted convolution with arbitrarily many charges. The former asynchronous-sparse-convolution-20261213 proof needed finite persistent charges to reduce to pure dyadic rays.

General UPN with fixed ordinary leaf bound: thin all exponents, repeated-power abundance converges uniformly in large bases by sum_{p>B}p^-2<=1/B. If finitely many persistent repeated powers have finite positive exponent>=2, their contribution rational, and the same proof gives finite core plus r>=2 ordinary rays with arbitrary odd multipliers. Otherwise infinitely many persistent finite repeated powers survive. No bound on repeated base count needed for this alternative; bounded count suffices for first branch. Both e parities and sibling included. No absolute a/e/L/K cap, nor forced W profile; no official node closed.

Prior: ../asynchronous-sparse-convolution-20261213/PROOF.md and ../terminal-denominator-uniform-20261209/PROOF.md. Independent Python Fraction prefix-sum check (local 219 profiles,6351 tails,657 shells,13166 coefficients; twice) and JS affine recurrence/composition enumeration (280,7000,840,14500; twice). Synthetic rational-limit rays, not actual prime paths or UPN witnesses. General proof above, not inference from finite tests. No Lean/Lake, kernel, axioms, official checker or submission. Full tree/lease/priority audit incomplete. Start main e2ac448405ba0e3d75290b87e980aafac3f3adb0.
