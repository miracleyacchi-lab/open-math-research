# Strict growth of the binary deficit and the sharp tripling exception

For positive integers a,e put d₂(a,e)=a+1−B₂(a,e), using the genuine ordinary-prime closure with distinguished primes 2 and 5. When a is replaced by an odd multiple at fixed e, the [divisibility theorem](../supply-and-anchors-20261204/DIVISIBILITY.md) proves d₂ cannot decrease. It increases strictly if the total ordinary excess E or the five supply B₅ increases. We give criteria that force this increment from the exponents.

**Small primitive packet.** Let r be an odd prime and write a=2^t r^k u, where u is odd and coprime to r. Whenever u>r,

$$ d_2(ra,e)\ge d_2(a,e)+1. $$

Indeed let n=2^t r^(k+1)<a and x=2^(n/r). The integer C=(x^r+1)/(x+1) is larger than r, except x=2,r=3: for x≥4 this follows from (x^r+1)/(x+1)≥(4^r+1)/5>r for r≥3, and for x=2,r≥5 one has (2^r+1)/3>r. Monotonicity in x follows, for example, by writing C=1+Σ x^(2i−1)(x−1) over 1≤i≤(r−1)/2. Every prime dividing both x+1 and C divides r, by the alternating sum. If r divides x+1, then vᵣ(C)=1 by the odd-prime lifting identity vᵣ(x^r+1)=vᵣ(x+1)+1. Otherwise x^r≡x modulo r shows r does not divide C.

Thus outside this exception some prime p divides C but not x+1. Since 2^n≡−1 modulo p, the order of 2 has the form 2^(t+1)r^i with i≤k+1. An i≤k would give x≡−1, so the order is 2n. In particular p differs from 2 and 5. This prime divides the enlarged binary source because ra/n=u is odd, and does not divide the old one because r^(k+1) does not divide a. It satisfies p≤2^n+1<2^a.

If p is already an ordinary old label, its incoming multiplicity increases. Otherwise it is a new label. Suppose d₂ did not increase. Both E and B₅ would then be unchanged. The exact factorization of the closure abundance A gives A′/A=1: all increments in ordinary exponents are nonnegative and their total ΔE is zero, hence the ordinary excess product D is unchanged as well. But in the new-label case

$$ {A'\over A}\ge {1+2^{-ra}\over1+2^{-a}}(1+1/p)>1. $$

This is a contradiction. Finally x=2,r=3 implies a is odd; v₃(2^(3a)+1)=v₃(2^a+1)+1 increases the incoming multiplicity of the old ordinary label 3.

**Consequence for exponent multiplicities.** Write m for the odd part of a, Q for its largest prime if m>1, and c=v_Q(m). Beginning with 2^t Q^c, multiply successively by the other prime factors of m, counting multiplicity. Each step meets the strict criterion because its cofactor contains Q. This gives

$$ d_2(a,e)\ge d_2(2^t Q^c,e)+\Omega(m/Q^c). $$

If m/Q^c>Q, start with 2^t Q, insert all smaller primes first, then the remaining copies of Q. Each of the latter steps is also strict. Thus d₂(a,e)≥d₂(2^t Q,e)+Ω(m)−1 in this case.

## Tripling is strict except possibly at a=2

**Theorem.** For every e≥1 and every positive a≠2 one has d₂(3a,e)≥d₂(a,e)+1. At a=2 the increment is exactly 3·1[7∈U(2,e)]+1[13∈U(2,e)], so the exceptional equality really occurs, for instance at e=4.

Assume that the deficit does not increase. As above no ordinary excess or five supply increases, and A′=A. Every newly reached ordinary prime p then satisfies p>2^a, by the displayed abundance inequality. The quotient between the new and old binary sources is

$$ R={2^{3a}+1\over2^a+1}=2^{2a}-2^a+1>1. $$

It is odd, has no factor 5 because B₅ is unchanged, and none of its prime factors belong to the old closure. All its prime factors have multiplicity one. Every ordinary factor produced at a new vertex is likewise new, has only one source or ordinary incoming occurrence, and cannot lead back into the old closure. Also no new vertex supplies 5. Every new vertex is reached from R, since the old sources and vertices have already been expanded. Thus the new part is a forest of disjoint trees from the distinct factors of R, with at least one leaf per tree. Every leaf p satisfies p+1=2^h and h≥a+1, as p>2^a. The equality of the two deficits gives ΔB₂=2a, so two leaves would overspend. There is precisely one tree, it has one leaf and cannot branch. In particular R itself is prime.

For this single path, put f_j=1+2^j(2^a−1). Its first vertex R is f_a. For j≥2 the integer f_j+1 is twice the odd number f_(j−1)>1. Hence that next vertex must itself be prime: there are neither repeated supplies nor two children. The final vertex f₁=2^(a+1)−1 is the leaf. Thus equality requires f_j prime for *every* j=1,…,a.

If a is odd, the old ordinary label 3 acquires another incoming occurrence when the binary exponent is tripled, by the same lifting identity as above. For even a the small-packet theorem with r=3 rules out every a having an odd factor coprime to 3 greater than 3. The only remaining even exponents have the form a=2^t3^k. Consequently 10 does not divide a, so 11 does not divide 2^a−1 since 2 has order 10 modulo 11. For a≥10, as 2 generates the nonzero residues modulo 11, some j between 1 and 10 satisfies 2^j(2^a−1)≡−1 modulo 11. That f_j is larger than 11 and composite. At a=4,6,8 use respectively f₃=121, f₃=505 and f₄=4081 to reach the same contradiction.

At a=2 the additional binary source factor is 13, with its ordinary path 13 to 7. Each previously absent label contributes respectively 1 and 3 new dyadic units. Subtracting them from the binary exponent increment 4 gives the stated indicator formula.

All arguments concern the full closure, regardless of whether its budgets suffice. The [replay](verify_joint_grid.py) also tests the strictness and the exceptional formula wherever a pair of old and enlarged sources is available.

## A necessary Mersenne prime for any proper odd-multiple plateau

**Theorem.** If a≥3, u≥3 is odd, and d₂(ua,e)=d₂(a,e), then 2^(a+1)−1 is prime and is a *new* leaf. In particular every odd a≥3 gives strict growth for every proper odd multiple, uniformly over e. For a≤T the numerical starts that could have any plateau, over all u and e simultaneously, number at most π(T+1)+2 because a+1 must be prime.

As above, a plateau gives ΔB₅=ΔE=0, no new edges or source occurrences into old ordinary vertices, and no new five costs. Put x=2^(−a). The product F over the new vertex abundance factors must satisfy

$$ F=(1+x)/(1+x^u). $$

Each new vertex exceeds 2^a. Designate one ordinary child of each new nonleaf. Since incoming ordinary occurrences are unique, this partitions the new vertices into disjoint reverse chains, one per true new leaf. A leaf is a Mersenne prime 2^h−1 with h≥a+1. Each such entire chain has factor at most (1−2^(1−h))⁻¹ by the telescoping bound in the divisibility theorem, and distinct leaves have distinct h.

Suppose the proposed leaf at h=a+1 is absent. Then h≥a+2≥5 and every such h is odd: an even exponent greater than 2 gives a composite Mersenne number. Summing over all possible odd h≥a+2 yields Σ 2^(1−h)≤(2/3)x. Using ∏(1−t)≥1−Σt gives F≤1/(1−(2/3)x). Yet for 0<x≤1/8 one has (1+x)(1−(2/3)x)>1+x³≥1+x^u, contradicting the required F. This forces the stated new prime leaf.

**Growth in any geometric progression.** Fix a₀≥1 and an odd multiplier u>1. Choose any prime p dividing a₀u+1 and let d be the multiplicative order of u modulo p; p∤u. At each index j=1+kd with k≥1, the integer a₀u^j+1 is divisible by p and exceeds it, hence is composite. The next multiplication must strictly increase the deficit. All other steps are nondecreasing. Consequently d₂(a₀u^J,e)−d₂(a₀,e) is at least the number of such indices j<J, uniformly over e. For fixed e the deficit tends to infinity at least linearly in J. This statement applies also to prime powers of a single unbounded exponent index.

**A uniform multiplicity bound when a=2s.** Suppose s>1 is odd, Q is its largest prime, c=v_Q(s), and Ω counts prime factors with multiplicity. If Q≠3 then 2Q^j+1 is divisible by 3 and larger than 3 at each positive even j. Thus the Mersenne criterion ensures strict growth at each such step from 2Q^j to 2Q^(j+1). If Q≡1 modulo 3, this holds at all positive j. If Q=3, use the strict tripling result after the first step. Starting with the c powers of Q then inserting all smaller factors by the small-packet criterion, one obtains

$$ d_2(2s,e)\ge d_2(2,e)+\Omega(s/Q^c)+\lfloor(c-1)/2\rfloor
           \ge d_2(2,e)+\lfloor(\Omega(s)-1)/2\rfloor. $$

In an exact solution d₂(2s,e)=0 and d₂(2,e)=3−B₂(2,e). As the binary source at exponent 2 is 5, write H₅(e)=Σ v₂(p+1) over the ordinary five-source closure alone, so B₂(2,e)=1+H₅(e). It follows that Ω(s)≤2B₂(2,e)−4=2H₅(e)−2 for s>1. For each fixed e and any prescribed finite alphabet of primes dividing s, only finitely many s are therefore possible. This imposes no restriction on the immediate-child product M₂; the possibility of growing prime factors of s remains.

## Odd binary exponents and other fixed dyadic orders

At a=1 the binary source already supplies 3. If there were a plateau on moving to u≥5, no new Mersenne leaf could have h=2. The unrestricted total chain bound for h=3,5 and the remaining odd h≥7 is at most (4/3)(16/15)(48/47)=1024/705<16/11; for the tail use Σ 2^(1−h)=1/48. The required new abundance is (3/2)/(1+2^(−u))≥16/11. At u=3 use the extra ordinary 3 from the binary source. In combination with the Mersenne criterion, **d₂ grows strictly along every proper odd multiple of every odd starting a**. Factoring an odd a one prime at a time now gives d₂(a,e)≥d₂(1,e)+Ω(a). Every exact solution with odd a thus satisfies Ω(a)≤B₂(1,e)−2.

Here is an extension of the multiplicity bound to each fixed binary-exponent order t≥1. Set b=2^t, choose a prime p dividing b+1 and a prime z dividing bp+1, and put L=max(p−1,z−1). For an odd prime Q≠p, each positive j divisible by the order of Q modulo p makes bQ^j+1 a composite multiple of p. For Q=p, each j=1+kd with positive k and d the order of p modulo z makes bQ^j+1 a composite multiple of z. Each such j forces a strict step. Among j=0,…,c−1 this gives at least max(0,⌊(c−2)/L⌋) strict steps, uniformly over Q. For s>1 start with all copies of its largest prime Q as above. Each remaining multiplication by a smaller prime is strict. Consequently

$$ d_2(bs,e)\ge d_2(b,e)+\max(0,\lfloor(\Omega(s)-2)/L\rfloor). $$

Every exact solution at fixed t,e satisfies d₂(b,e)≤0 and Ω(s)≤L(1−d₂(b,e))+1. In particular a finite allowed prime alphabet for s leaves only finitely many binary indices at every fixed t,e. This bound by itself does not bound the size of a prime in that alphabet.

## A second mandatory label

With a≥3, a proper odd-multiple plateau forces not only the new Mersenne leaf L=2^(a+1)−1 but also at least one of these alternatives: the prime 2L−1=2^(a+2)−3 actually supplies L as a new parent, or 2^(a+3)−1 is another new prime leaf.

Indeed a is even since a+1 is an odd prime. If the first alternative fails, every parent of L has size at least 4L−1. The whole chain beginning at L then costs at most (1+1/L)(4L)/(4L−2)=1/(1−3x/4), with x=2^(−a). This bound holds as well when no parent is assigned to L. If the second alternative also fails, the remaining distinct leaf exponents are odd and at least a+5, so Σ 2^(1−h)≤x/12. The total contribution would be at most 1/((1−3x/4)(1−x/12))≤1/(1−5x/6). This is strictly less than the required (1+x)/(1+x^u), since (1+x)(1−5x/6)>1+x³ at 0<x≤1/8. In particular every a≡6 modulo 30 has strict growth on every proper odd multiple: a+3 is divisible by 3 and 2^(a+2)−3 is a multiple of 11 larger than 11.

The arithmetic of both leaf obstructions is formalized in [MersennePlateau.lean](MersennePlateau.lean). It proves the geometric sum bound and the finite complement-product inequality for every list of exponents spaced by at least two, then the two strict comparisons against the plateau target. Connecting those hypotheses to the actual prime-factor graph uses the preceding paper proof. [Kernel replay](MERSENNE_PLATEAU_LEAN_LOG.txt)

## A two-source consequence using only the isolated five supply

Write W for Σ v₅(p+1) on the five-source closure alone and d(e)=e−W for its isolated five deficit. The [single-source factorization](../supply-and-anchors-20261204/EVEN_SUPPLY.md) gives 2^(1+H₅)5^W D=(5^e+1)F with ordinary abundance F and excess product D. Its directed graph has the same leaf and parent bounds as for two sources. In particular F/D<11/4 follows by the [matching/chain estimate](../supply-and-anchors-20261204/COLLISIONS.md): with excess E one has F<(11/4)(1+E/8) and D≥3^E. Thus for every e≥1,

$$ 2^{H_5(e)+1}< (11/4)(1+5^{-e})5^{d(e)}<4\cdot5^{d(e)}. $$

For an exact solution with a=2s, odd s>1, the preceding multiplicity bound immediately yields **Ω(s)<2 log₂(5) d(e)**. For odd a, the old binary source at exponent one supplies 3. It contributes to H₅ only the extra v₂(4)=2 units if 3 was not already reached, so B₂(1,e)=1+H₅+2·1[3 absent from the five-source closure]. Consequently **Ω(a)<log₂(5)d(e)+2** for every exact solution with odd a; the additive 2 can be removed when 3 already occurs in the five-source closure. These inequalities constrain the binary exponent using the isolated opposite-source deficit and require no cutoff on either immediate-child product.
