# Complete all-rank CRT progressions from the stable lower binary-many-factor theorem

30 Dec 2026 JST. Mathematical corollary, independently auditable, characteristic zero. Fix any integer k≥4 and any gap 1≤δ≤k−2. Then infinitely many formats (P¹)^k×P^{n−1}×P^{n+δ−1} have all secants of expected dimension, in an explicit arithmetic progression of n below. This does not assert every n or gap0. The proof does not assume a pre-existing upper witness, finite seed computation, or unrestricted AOP.

Let q=2^{k−1}, C=q(k−1−δ)/2, and set t=C(k−1+δ). Here C is a positive even integer and C≥q/2. The independently audited binary-many-factor stable lower theorem AOP-Binary-Many-Factors-Two-Large-Stable-Lower-Uniform.md gives actual independent tangent sum at r=q n−C for all sufficiently large n. Ambient N=2q n(n+δ), tangent dimension D=2n+δ+k−1, exact codimension of this generic tangent sum equals N−rD=t. For large n with D>t, this r is the true floor, R=r+1 the next true upper critical rank. The generic tangent codimension δ_R at rank R is nonnegative and ≤t by monotonicity of sums.

The independently proved primitive SL-center congruence (AOP-2-Primitive-SL-Divisibility-Ceiling-to-Floor.md) states for EVERY generic rank-R tangent codimension that gcd(R,a_i) divides it for each vector factor size a_i. It does not require an upper bound to be known. Hence δ_R is divisible by lcm(gcd(R,n),gcd(R,n+δ)).

Put A=C−1 (positive odd integer) and B=C+qδ−1. Choose n in the simultaneous progression
    n ≡ 0 (mod A),     n ≡ −δ (mod B).
It exists by the Chinese remainder criterion: gcd(A,B)=gcd(A,qδ)=gcd(A,δ), since A is odd and q a power of 2. This gcd divides δ. Every unbounded such n has gcd(R,n)=A and gcd(R,n+δ)=B, since R=q n−A=q(n+δ)−B. Consequently δ_R is divisible by G=lcm(A,B).

For k≥5, using gcd(A,B)≤δ we have
    G=AB/gcd(A,B) ≥ AB/δ > q(C−1),
    q(C−1)/C ≥ q−2 > 2k−3 ≥ k−1+δ.
The strict inequality q−2>2k−3 holds at k=5 (14>7) and is preserved when k increments, since q doubles. Thus G> C(k−1+δ)=t. For k=4 the two values δ=1,2 are explicit: respectively C=8,A=7,B=15,G=105,t=32; and C=4,A=3,B=19,G=57,t=20. Again G>t. Therefore 0≤δ_R≤t<G with G|δ_R forces δ_R=0. The actual generic upper tangent span is full, without needing a separate geometric upper construction.

The independent floor r and full ceil R imply every rank below r and above R by restriction/extension, respectively. Since the progression contains arbitrarily large n, this gives an infinite all-rank format theorem for every k≥4 and every positive gap strictly below k−1. The adjacent gap k−1 is already covered for every n by the separate uniform perfect-gap parity theorem. The k=3 δ=1 format is already handled by the direct two-neutral-quotient induction, and not claimed via this CRT argument. This corollary is conditional only on the cited audited characteristic-zero lower and primitive proofs, not on any unverified ceiling.
