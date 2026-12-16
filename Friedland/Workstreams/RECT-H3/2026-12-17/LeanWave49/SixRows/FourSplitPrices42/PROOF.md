# Six-row handoff: numerical and differential identities

## Parameters and statement

Take integers D≥1, K≥D+3, b=K+D, m=b+D, d=D+1, c=m+l, 1≤l≤m,
R=3m+1. Define w by
~~~
   Kl = (D+2)m + 2(m+1) + w.                                   (1)
~~~
Suppose that s is a positive integer, and
~~~
   s<l,       0<w≤sd,       w+sd≤m+d,         w≤K+l−3,           (2)
   H := 2(m+1)+w−Ks ≥ 2d+(l−s),     l≤b−s.                    (3)
~~~
Then R actual tangent spaces span the six-row space and the literal
finite-grid witness exists. The last inequality in (3) can be replaced
by l≤m−s+1 and l−s≥D+1, using the erasure refinement at the end.

This is a critical-rank result whenever 3(w+2)≤b+c+4: indeed (1) says
2bc=m(b+c+4)+w+2, so the ceiling of 6bc/(b+c+4) is precisely 3m+1.
The positive w excludes the earlier low-to-low orbit price. For example
all D≥6 give b=3D+2, c=6D+9, R=12D+7, with K=2D+2, l=2D+7, w=4, s=1.
One also has b=3D+9, c=6D+13, R=12D+28 for D≥3, with K=2D+9, l=2D+4,
w=D−2, s=1. These are strict six-row cases.

## Linear facts and the directional test

Use three disjoint first-axis basis pairs indexed A,B,H, of respective
sizes m,m,m+1. Distinguish the integer H in (3) from the name of the
third group. For each group i let tᵢ be distinct slopes, yᵢ middle
vectors spanning the b-space, and Zᵢ third vectors. The unperturbed first
factors are aᵢ+tᵢⱼ bᵢ. A trilinear annihilator restricts on this pair to
two maps fᵢ,gᵢ:C→B*. Its own radial equations are
~~~
 (fᵢ+tᵢⱼ gᵢ)(z)[yᵢⱼ]=0     (all j,z).
~~~
The full middle-arm equations give (fᵢ+tᵢⱼ gᵢ)(Zᵢⱼ)=0. Evaluating
the radial equations on that vector, using distinct slopes, the direct
tests from the first arm at the same label and the spanning of yᵢ,
one gets fᵢ(Zᵢⱼ)=gᵢ(Zᵢⱼ)=0. Thus at a target i we may quotient C by
its own third vectors. Every other label (y,z) supplies the ordinary
matched pair fᵢ(z)[y]=gᵢ(z)[y]=0.

For a donor of M labels with slopes t, define
~~~
 Tᵤ(f,z;i) = (Δᵤ(tⱼ,tᵢ) f(z)[yⱼ])ⱼ  mod {(W[yⱼ])ⱼ : W∈B*}.
~~~
Here Δᵤ(x,y)=Σ_{h=0}^{u−1} x^{u−1−h} y^h is the polynomial divided
difference. Diagonal terms are immaterial by the ordinary tests.
An incoming completed derivative at i is Tᵤ(f,z;i)=0. There are M−b
scalar rows per i. Keep the unreduced variables W when recognizing
open conditions; since y spans, W is unique for each accepted row.

We use the following established components of the two-plane method.

1. When a target of N labels has K'=2b−N, an open chart of the radial
   equations represents (f,g) as (U X,V X), with X mapping the third
   quotient of dimension l' to a K'-space, U,V:ℂ^K'→B*. The projection
   pencil may be required to have no singular direction: Ux,Vx are
   independent for every nonzero x. This is the pivot and erasure
   argument of PrefixOpen37.make_chart and GenuinePairs37.
2. For a donor M=b+D' with M≤N+1, if 0<l'≤M and
   (D'+2)M<K'l', its M ordinary pairs and all D'M completed rows are
   independent on the K'l' reduced variables for some exponent and
   vectors. Indeed use Prefix.partial_parameters with J=D', the
   prefix construction and the chart just cited. The rank upper bound
   on the remaining kernel is K'l'−(D'+2)M and there are precisely
   (D'+2)M rows. In particular deleting s complete derivative blocks
   leaves all remaining rows independent.
3. For a residual subspace X of maps into the coefficient space, the
   matched-pair criterion (TwinSupply37, GenuinePairs37) supplies n
   actual further matched pairs with zero common kernel if dim X≤2n
   and every intersection with maps to a fixed line has dimension ≤n.
   The second condition is automatic if l'≤n. We also use the following
   partial selection consequence: d matched pairs can be chosen
   independently on X if dim X≥2d+l'. At each step a remaining space
   of dimension >l' has some z at which its image has dimension ≥2,
   by evaluating on a basis. For independent x,x' in that image,
   some y makes the two tested columns independent, by Pencil.pair.
   This reduces dimension by two. Each asserted rank is open.

## The two scales and the activation

Index labels of the H group by a set of size m+1. Mark disjoint subsets
S and P of sizes s and d respectively; (3) implies s+d≤m+1. Write
~~~
 Z_H,i = Σⱼ αᵢⱼ Z_A,j + ε² Wᵢ      (i∈S)                     (4)
~~~
with arbitrary coefficients and vectors, leaving other H vectors free.
In the first factors use a second amplitude η multiplying the tilts
~~~
 A → B : tᴜ a_B,        B → H : tᵛ a_H,
 H → A,B : tʷ' a_A + ε t² a_B,
~~~
where u,v,w' are fixed nonnegative exponents chosen below. At η=0
adjoin the completed derivative rows of the first two donors, and
for H the row T_{w'}(f_A,Z_H,i;i)+ε T₂(f_B,Z_H,i;i)=0. These follow
from actual tangent equations at η≠0 by the same two-label subtraction
as FluxTilt39.genuine (interchange primary and secondary monomials);
for equal indices use the ordinary tests.

At η=0 the H target is separate. For the A and B targets, when ε≠0,
(4) and the own vanishing of A imply the ordinary A tests at Wᵢ,
i∈S. They also allow us to divide the mixed H derivative at such i
by ε, obtaining
~~~
 ε T_{w'}(f_A,Wᵢ;i)+T₂(f_B,Z_H,i;i)=0.
~~~
At i outside S keep the unscaled mixed derivative. These tests are
polynomial in ε. At ε=0 they split: A gets just the H derivatives
outside S, B gets the A derivatives everywhere and the H derivatives
on S. For each target we prove the resulting injection separately.
They are simultaneous nonempty rank opens in the same affine variables:
slopes, all y, Z_A,Z_B, remaining Z_H, α and W. The exponents are
chosen by the primary donor of each target, with no conflict. Lifts
to the ambient C are performed by choosing the target's own Z vectors
as basis vectors and realizing quotient data in a complement.


The head inequality with (1) actually implies l−s≥D+1: (D+2)m<K(l−s) and K≤m. The Lean hypotheses therefore just take l+s≤m+1 for the last bound.
