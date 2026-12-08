# Independent review of the full both-parity tail

2026-12-08 JST. Reviewed source:
`../FULL_THREE_FIFTHS_TAIL.md`, SHA256
`3019cf7e4e4f81aa101fedf55961f2e372f93842e702984b1a0c411f06b8024d`.
Reviewer: the relation-incidence agent, independent of the tail author.

**Result: PASS.** The full geometric input has been independently
reviewed at hash
`69f7dad69db5122a9c5d9836beee0f84a4d8daf27b725d26aed32c19a22a5105`
in `FULL_UNIVERSAL_INDEPENDENT_REVIEW.md`. The reviewed tail is therefore
an unconditional consequence of the stated paper geometry and inherited
stacking theorem. It remains a tail theorem, not a resolution of the
assigned parent's unbounded remaining smaller-width range. No geometric
Lean formalization is claimed.

## 1. Critical counts and the full input

The cap-20 arithmetic audit already checked the identities

    gamma*D=C+4sigma,  q*gamma-Z_nu(gamma)=sigma,  0<=sigma<D,

and the endpoint-inclusive equivalence at each width parity:

    0<gamma<=g  if and only if  m>=M_nu(g).

Those identities are independent of which proved positive cap g is
used. Thus they apply both to the three-fifths cap and to the sharper
intersection cap. The required mixed count is still exactly k=r-aq,
and q heads give exactly aq+k=r points. For the sharper cap one uses
`k<=K3_plus<a`, rather than the narrower `k<=floor(9a/10)`; this is
enough for the same expected-core-rank and Z3>gamma arguments.

The low-surplus geometric witness may be the inherited suitable tuple,
as stated in the full detector theorem. The unrestricted open and
exact-budget stacking interface apply to both ranges. The head may
depend on the plane; neither the tail nor its proof changes that
quantifier to a single head detecting all planes.

## 2. Three-fifths arithmetic

The exact cap is `4 floor(9a/10)-3a`. Its lower bound
`(3a-18)/5`, together with the retained nu1 cap lower bound, gives
the common parity threshold estimate in Section 4. I independently
recomputed the division

    5a(a-2)^2/(6a-36)-(a-2)/2
      =5a^2/6+7a/6+43/3+80/(a-6),

the a=257 remainder and all six comparison-table rows. The resulting
both-parity sufficient bound with linear term 7a/6 and constant 17 is
correct. It is subsequently improved by the sharper cap.

## 3. Exact sharper endpoint and dominance of nu1

The full two-cap endpoint is

    K3_plus=min(floor((41a-116)/45),floor(10a/11)),
    G3_plus=4K3_plus-3a.

The second floor includes the epsilon correction exactly: the slack
`10a-11k` has the parity of k, so when k is odd a nonnegative slack
is already at least one. Every positive gamma in the required residue
class below G3_plus is therefore covered, without a hidden congruence
exception.

For odd a>=277, the proposed comparison cap g=G1+2 is admissible:

    45g<=27a+90<=29a-464,
    11g<=33a/5+22<=7a-epsilon.

Its residue is exactly the nu3 residue. The strict difference

    Theta(G1)-Theta(G1+2)
      =a(a-2)^2/[G1(G1+2)]
      >(a-2)^2/(a+2)>2

exceeds the entire less-than-two parity-rounding allowance. Hence
`M3(G3_plus)<M1(G1)` and `T_plus=M1(G1)` in this range. The argument
is an all-dimensional inequality, not an extrapolation from examples.

I independently recomputed all ten odd axes 257 through 275 in the
final table, obtaining exactly the recorded G3_plus, M1, M3, T_plus
and explicit ceilings. The exceptions at a=265 and a=275 to the
identity T_plus=M1 are real and correctly retained. Every one of
these ten starts satisfies the displayed uniform bound.

For an additional independent check of that uniform bound, the retained
nu1 estimate follows directly from G1>=(3a-16)/5 and the identity

    5a(a-2)^2/(6a-32)-(a-2)/2
      =5a^2/6+11a/18+277/27+4000/[27(3a-16)].

At a=257 its residual constant plus the parity allowance two equals
`16927/1359=13-740/1359<13`, and it decreases with a. Thus the final
both-parity bound

    m>=ceil(5a^2/6+11a/18+13)

is valid for every odd a>=257, including the ten separately checked
small axes.

## 4. Original factors and scope

The nonzero minor is an original N-square three-arm tangent minor,
N=am^2, with degree at most 2N in each actual factor coordinate.
The Cartesian grid argument fixes exactly R_a(m) arrays x,y,z in
Fin(2N+1) before quantifying over the target tensor T. The consequent
U,V,W solve the original three-arm linear expression. This is tangent
spanning at the critical count, not an assertion about maximum tensor
rank. Earlier one-parity bands, isolated formats and both-parity tails
remain available as a union.

The finite arithmetic checks establish formulas and transcription.
Their role is separate from the independently reviewed geometric proof.
