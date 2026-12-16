# Polynomial bins: widths, dual moments, completed derivatives

Use all m interpolation nodes rather than selecting a minimal prefix.
The padded width of bin j is
min(k, floor((j+1)m/l)+1)−min(k, floor(jm/l)); a redundant endpoint,
when present, gets coefficient zero. The sum of widths is at most
k+d−1. Every column meeting the bin has its prescribed exponent below
this width. This proves the literal finite coefficient evaluation with
no divisibility assumption (BinWidths28).

Write V for the ordinary Vandermonde matrix of the distinct nodes t_i.
Put R_ai=t_i^(m−1−a) and Y_is=(V inverse)_(m−1−s,i).
These are inverse matrices. Therefore, for r≤a,

    Σ_i R_ai t_i^r Y_is = [s+r=a].

This is the whole moment identity required by the marker construction;
no characteristic-polynomial remainder calculation is necessary.
Writing t_i^r Y_i0 in the columns of Y gives a triangular expansion
with leading coefficient one in column r. In particular Y_i0 cannot
vanish, or an entire row of Y would vanish by induction (BinMoment28).

The completed divided difference is
D_u(x,y)=Σ_(r<u) x^r y^(u−1−r), equal off the diagonal to the honest
quotient (x^u−y^u)/(x−y). Summing the moment identity shows that for
u≤a+1 the row at a is a pulse on exactly the indices s≤a<s+u, with
coefficient y^(u−1−(a−s)). This extends by linearity to any projection.
The triangular expansion also realizes any padded direct coefficient
polynomial on the initial block, up to the common nonzero scale Y_i0.
These statements are proved in BinProject28. They are algebraic
ingredients of EVEN_FOUR §2, not an assertion that all blocks have
already been simultaneously realized.
