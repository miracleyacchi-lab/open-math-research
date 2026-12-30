# Unit-remainder factor appending, both criticals, and arbitrary-length nonperfect chains

PAPER theorem, 30 December 2026 JST. Strengthens the exact unit-remainder four-factor corollary: the base may be a tensor product of any number of actual physical factors. This is not a theorem for arbitrary appended dimensions.

Let a physical Segre format have ambient dimension V=∏ a_i and affine tangent dimension D=1+Σ(a_i−1)>1. Suppose p≥1 generic full tangent spaces are independent (true dimension pD). Append ONE physical factor of dimension d≥2 and assume

    ε=V−p(D+d−1) ∈ {−1,0,1}.

The enlarged format has ambient dV and tangent dimension D′=D+d−1. All its ranks have expected generic tangent dimension.

Proof: split the appended coordinate into d lines and use actual pure marks supported in each line. A target line receives its own base full tangents and one actual simple base tensor from EACH mark in other lines, contributed by its appended-factor arm. These base pure tensors span the base ambient and hence every quotient. Fixed-line count uses independent physical mark variables; all finitely many rank opens on the shared actual parameter space intersect.

If ε=0, p marks per line give independent full span, true perfect r=dp; subset/extension gives all ranks. If ε=1, uniform p gives exact floor dp and codim1 per line; actual ceil dp+1 as d/D′<1. Append one pure mark to one line. The simple tensor supplied to every other line and included in its own tangent simultaneously avoids each remaining hyperplane by the common open on the new actual pure factors. Thus ceil spans. If ε=−1, uniform p gives ceil dp spanning. For floor dp−1 put p−1 marks in one line and p in all others. In all other lines own p independent tangents and simple points have total count V, hence full independence. In the designated line own p−1 independent tangents (subset from p) and simple points have total count V+1−D≤V, hence all independent. The target line decompositions prove true floor. All other ranks follow by subset and appending. The affine tangent dimension bound is universal throughout.

## Arbitrarily many nonperfect physical appendings

Fix ε=±1 and p≥1. Let an initial format have true p independent tangents, V−pD−ε>0. To append d=1+u with u=(V−pD−ε)/p a positive integer, the condition above holds exactly. In particular all ranks of the enlarged format are known, and p is still independent there (its critical floor is dp or dp−1, at least p for d≥2). New data

    D′=D+u=(V−ε)/p,   V′=V(1+u).

The next required u′=(V′−pD′−ε)/p has the exact expression

    u′=u (pD′+ε)/p=u V/p.

Therefore, for any desired positive number J of appendings, if initially u>0 is divisible by p^(J−1), all J prescribed u's are positive integers: at each step at most one factor p is lost in the integer divisibility guarantee, since u′=u V/p. At every step d=1+u≥2, the newly enlarged format has the exact nonperfect signed remainder ε, both criticals and all ranks expected, and the fixed p remains independent. No claim for the next step once divisibility is exhausted.

Such seeds with arbitrarily large p and any J exist without any unknown rank theorem. For example take two initial physical dimensions a,b≥p with gcd(ab,p)=1 (e.g. a=b=p+1), third c≥p chosen large. True p independent initial pure tangents are witnessed by p coordinate triples (i,i,i), since their three Hamming radius-one supports are pairwise disjoint. The condition

    (ab−p)c−p(a+b−2)−ε ≡ 0 mod p^J

is solvable by gcd(ab−p,p)=1, and can be satisfied with arbitrarily large c (for p=1 the congruence is vacuous). Then u is a positive integer multiple of p^(J−1). This yields actual all-rank nonperfect formats of any prescribed order at least four, along explicit infinite arithmetic progressions of base c with recursively determined appended dimensions. The physical dimensions can be highly skewed, so this is only a family, not an unresolved central-region classification.

It also consumes any stronger actual prior base pure-rank theorem satisfying p-independence and the congruence, e.g. the audited moving central local families at q_ext=0 (if their exterior condition and congruence are simultaneously compatible). No numerical determinant, no generic aggregate direction, and no unproved local mixed theorem are needed for this addendum.