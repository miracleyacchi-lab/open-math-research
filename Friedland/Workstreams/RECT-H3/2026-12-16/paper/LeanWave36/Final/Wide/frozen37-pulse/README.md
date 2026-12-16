# Two cyclic pencils: unrestricted mixed B/C arms

## Exact Lean statement (M, local verification)

In namespace RectangularH3.Wide29.Poles, with natural a,b,c,p,y:

    total_arm (ha : 3≤a) (hb : 0<b) (hr : b≤p) (hc : c≤y)
      (hy : a*b*c≤b*y+c*p) : NatRealized a b c 0 0 y p

Equivalently, the useful band form total_band assumes D+p=ab, b≤D,
b≤p and Dc≤by (a≥3, b>0) and returns the same realized chart.
Neither b≤a nor p−b+2≤a nor any bound on c nor any divisibility
condition is needed. There are no full owners and no A-arms in this
local theorem. It does not discharge the remaining marked-owner
geometry or all of PaperInputs by itself.

## Proof and relationship to the actual tangent map

For three rows write p=b+r, y=c+s, truncating r at b and s at c.
The volume condition becomes bc≤rc+sb and truncation is harmless.
The zero-width case is immediate. Assume b,c>0. Use cyclic indices
u mod b and v mod c. Let F,G,H denote the three slices of a dual
tensor. First install b C-arms with row vector (1,−λ,0) and B-vector
(1,λ,...,λ^(b−1)) for the b distinct b-th roots λ. Then install c
B-arms with row vector (−μ,0,1) and C-vector of powers of μ for the
c distinct c-th roots μ. The roots-of-unity Vandermonde equations give

    G(u,v)=F(u+1,v),       H(u,v+1)=F(u,v).

Add r C-arms with row vector (0,−2,1) at positions
floor((b(t+1)−1)/r), 0≤t<r, and s B-arms with row vector (0,−3,1)
at the successors of positions floor((c(t+1)−1)/s), 0≤t<s.
An empty list requires no division. Thus along any forward diagonal,
f(n)=F(i+n,j+n) satisfies f(n)=2f(n+1) whenever floor((i+n)r/b)
jumps at the next step, and f(n)=3f(n+1) for the analogous second
pulse. A double pulse forces f(n)=0.

Suppose f(1) is a nonzero maximum in squared norm on the whole torus.
Its preceding edge must have no pulse. In every interval of N steps
the two floors together have at least N−1 jumps, since
r/b+s/c≥1. Hence at the next step at least one pulse is forced.
Two would contradict f(1)≠0; one propagates nonvanishing. Induction
gives exactly N−1 pulses on the initial N edges for every N≥1.
But over bc edges the exact count rc+sb is at least bc. Thus F=0,
and G=H=0. The actual coordinate-duality theorem pure_from_dual now
gives surjectivity of the augmented tangent matrix. For a>3 either
y≥2c or p≥2b by the volume inequality; peel one whole plane and
apply induction using the common-open split theorem.

## Modules, audit, limitations

Build in order (independent rows in either order):

1. WidePulse37, WideWheel37;
2. WidePropagation37, WidePencil37;
3. WideTorus37;
4. WideBiPulse37;
5. WideTotalArm37.

Direct prior inputs include WideDual32, SplitFin26 and WideBand34
and their existing dependencies. This proof does not use finite
rank experiments or postulate generic-position assumptions. The
compiler and leanchecker logs concern these modules in the working
Lean 4.33.1 setup, not an official Left to Solve submission verdict.
