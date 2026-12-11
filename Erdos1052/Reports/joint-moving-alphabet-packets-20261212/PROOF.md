# Simultaneous cyclotomic packet packing for arbitrary repeated prime bases (2026-12-12 JST)

## Provenance and scope

Paper proof, no Lean or official acceptance. Original Erdős 1052 and both R2 children remain open. Exact R2 source reread, blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Targeted archive review discovered that the preceding 2026-12-12 paired-cyclotomic-superlinear report's global comparison against the power-law bound missed the stronger 2026-12-05 auxiliary-prime-local-charge and adaptive-modulus reports. Those reports already prove tau(oddpart(e)), tau(oddpart(a)) = O_epsilon((log(K_beta+2))^(2+epsilon)) for the single-five alphabet, using the maximum *local* cross charge. The present argument does not claim that result as new. Credit also logarithmic-divisor-packing-20261205 for tensor cyclotomic identities and disjoint leaf packing. New extension: joint bound across all odd repeated sources plus the charged binary packets, an explicit moving-alphabet bound, and a local small-leaf witness for arbitrary multi-base packet groups. Full historical novelty not audited.

## 1. General exact balance and local charge

For a unitary perfect n=prod p^f_p, prod(p^f_p+1)=2n. Necessarily 2 divides n (otherwise the binary valuation forces one odd component, impossible). Let S={2} union {q odd prime:f_q>=2}, h=|S|; ordinary primes are all remaining prime bases of n (odd, exponent one). Each ordinary prime occurs exactly once in all source and ordinary-successor factors, by its valuation in the equation. Direct edges to ordinary children strictly decrease labels. The complete ordinary descendant forests belonging to disjoint source packets therefore have disjoint vertices, even across DIFFERENT bases. A leaf lambda has lambda+1=prod_{r in S} r^j_r with j_2>=1. No assumption on number or sizes of repeated bases.

For each beta in S write f_beta=b*u (b dyadic, u odd). Partition beta^f_beta+1 into Q_d=Phi_{2d}(beta^b), d|u. A group g of disjoint packets has product Q and union of complete ordinary forests, F_g=prod_p(1+1/p). Cancellation gives Q F_g=prod_{r in S}r^c_r, where c_r is the valuation of Q plus all ordinary-successor contributions in the group. In particular individual packet c_r are nonnegative integers. Call a packet/group charged when c_r>0 for some r!=beta. Each odd-source packet is charged: Q_d>1 (complex roots of Phi_{2d} are not 1), beta does not divide Q_d, and a direct other repeated factor or an ordinary root (its even successor) supplies a foreign base. Repeated factors may be supplied by many packets, and are NOT assigned as ordinary vertices. This avoids imposing false uniqueness on repeated primes. Let J_2 be the number of charged binary packets, and K=max(1, all individual foreign charges c_r across all sources and packets). The bound uses this local maximum, not a priori bounds on f_r, total transfer, or forest depth.

## 2. Exact tensor grouping

For d0|u, on each prime q axis of u=q^j*... let c=v_q(d0). Group the first c+1 positions 0,...,c and leave the later positions singleton. Tensor across the axes. Using, when q is odd and q does not divide d,
prod_{i=0}^c Phi_{2d q^i}(z)=Phi_{2d}(z^(q^c)), and
Phi_{2d q^i}(z)=Phi_{2dq}(z^(q^(i-1))) for i>=1,
each group product is Q=Phi_{2R}(beta^m), R odd squarefree. Here m=b times q^c for each prefix coordinate and q^(i-1) for each singleton, so m>=b*d0. Group size <=tau(d0). Normalized degree D=m phi(R). For integer threshold M>=2 and f_beta>=M: if b>=M take d0=1. Otherwise select d0|u with b*d0>=M, using a single prime >=M/b when available (tau=2), or multiply prime factors with multiplicities up to the first crossing M/b, giving d0<(M/b)^2<=M^2. Thus every group has at most D_M=max(2,max_{1<=j<M^2}tau(j)) packets, also at most M^2. Classical elementary divisor bound D_M=O_epsilon(M^epsilon) for every epsilon>0 (use tau(j)=O_delta(j^delta), delta=epsilon/2). If f_beta<M, simply use tau(u)<=f_beta<M.

## 3. Explicit threshold and local leaf witness

Write ell_r=bitlength(r), A=sum_{r in S}ell_r, C=2*30^(h+3)*h^5*prod_{r in S}ell_r, L=1+bitlength(8KAC), M=64CL. These are explicit integers even for moving S. For any charged tensor group with m>=M and at most M^2 original packets, each foreign charge c_r<=KM^2. We prove it has an actual ordinary leaf lambda with lambda+1<=2^M.

Let f=Q/beta^D. Mobius product for R squarefree gives log f=sum_{d|R}mu(R/d)log(1+beta^(-md)), whence |log f|<=2*2^-M. The cancellation identity gives f F_g=T=beta^(c_beta-D) prod_{r!=beta} r^c_r, a positive rational S-unit; since some foreign charge is positive, T!=1 by unique factorization.

Choose one ordinary child of each nonleaf to partition into ascending paths starting at distinct true leaves. For successive labels p,p', p'>=2p-1, hence reciprocal sum of one path is at most 2/(lambda-1)<=4/(lambda+1). Suppose every leaf has lambda+1>2^M (including an empty forest). Since leaf successors are distinct S-smooth integers, the Rankin tail gives
0<=log F_g<=4 sum_{t>2^M, S-smooth} t^-1
<=4*2^(-M/2)*prod_{r in S}(1-r^(-1/2))^-1
<=4^(h+1)*2^(-M/2).
Thus |log T|<=(2+4^(h+1))*2^(-M/2)<=2^(-M/4), since M>=8h+16. In particular |T-1|<=2^(1-M/4) and |log T|<=1. The own-base exponent |c_beta-D| <= (KM^2 A+1)/log beta <=4KAM^2; so every exponent has absolute value <=B=4KAM^2.

Apply Matveev in the explicit form Bugeaud–Mignotte–Siksek, Annals of Mathematics 163 (2006), Theorem 9.4, printed p.989: for positive rational bases r, nonzero T-1, t<=h nonzero exponents, degree one, modified heights <=ell_r, log|T-1| > -1.4*30^(t+3)*t^4.5*(1+log B)*prod ell_r >= -C(1+log B). Primary PDF https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf, p.989 visually checked this turn; DOI 10.4007/annals.2006.163.969. Zero exponents can be omitted. Since log_2 B<5L+12 and (M/4-1)>C(5L+14)>C*(1+log B)/log 2, this contradicts |T-1|<=2^(1-M/4). This proves the leaf witness. The constant choice is deliberately conservative. The proof uses no bound on own-base charges or radical rank, and works for any disjoint group with the indicated normalization and foreign charge bound.

## 4. Simultaneous bound

Let W_S(M) be the number of even S-smooth positive integers t<=2^M. Distinct leaves have distinct t=lambda+1. W_S(M)<= M prod_{r in S minus {2}}(1+floor(M/log_2 r)), simply by counting possible exponent vectors; counting composite/nonprime-minus-one candidates only enlarges it.

Use the grouping of section 2 for every source with f_beta>=M. Every odd group is charged; a binary group is charged if it contains any charged binary packet. Every counted group has a small leaf by section 3, and all such leaves are distinct across ALL sources. Each group contains <=D_M primitive packets. Therefore
1_{a>=M} J_2 + sum_{q odd in S, f_q>=M} tau(oddpart(f_q)) <= D_M W_S(M).
Small exponent sources contribute <hM, since J_2<=tau(oddpart(a))<=a, and tau(oddpart(f_q))<=f_q. In particular
J_2 + sum_{q odd in S} tau(oddpart(f_q)) <= D_M W_S(M)+hM.
This is explicit for variable S (though huge constants), rather than applying a separate independent leaf budget to each base. Also if the actual n has fewer than s true leaves with lambda+1<=2^M, the first inequality holds with s-1 instead of W_S(M). An arbitrary family of disjoint charged high-m groups of at most M^2 packets has the same joint leaf budget.

For fixed S, M=O_S(log(K+2)), W_S(M)<=M(M+1)^(h-1), and D_M=O_epsilon(M^epsilon), so the joint count is O_{S,epsilon}((log(K+2))^(h+epsilon)). Consequently if the joint count diverges along a fixed-alphabet family, K>=exp(c_{S,eta} T^(1/h-eta)) for each 0<eta<1/h and sufficiently large joint count T. It is a lower bound on a local transfer, not an exponent upper bound. In the single-five case the asymptotic order for the divisor counts is already known (the older reports additionally handle ALL binary packets), so this is not a new global single-five exponent. The general joint bound requires neither a fixed alphabet nor a bounded number of repeated bases for its explicit form, but its constant grows with S.

## 5. Limitations

No upper bound on S, K, a, e, or total leaf or exception count established. For bounded divisor counts and unbounded exponent prime magnitudes, this theorem alone is insufficient. It does not resolve the original H2 or either R2 child. The large alphabet and fixed-five residuals both remain open. Prior all-parity auxiliary-prime results are credited, not rerun end-to-end. The attached exact BigInt replay checks algebraic grouping, actual five classical UPNs, exact finite smooth counts and tails and constant margins; it does not prove Matveev or replace the paper proof. No Lean/kernel/checker/submission, no other workstream or schedule changes. Targeted prior audit, not a complete archive reproof or global literature-priority claim.
