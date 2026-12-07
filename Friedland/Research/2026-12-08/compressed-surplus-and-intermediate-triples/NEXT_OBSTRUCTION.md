# Remaining target and a precise obstruction at m=a²

2026-12-08 JST. The original square parent remains OPEN. The new sufficient tail and critical-divisibility class should be retained; neither is a replacement for all remaining widths.

## What the two current constructions cannot directly do

The uniform allocation proof in `triple/INTERMEDIATE_REDUCTION_AND_OBSTRUCTIONS.md` shows that, at every odd a>=13 and m=a², no disjoint pure pair/triple first-axis allocation can meet the critical point budget, even assuming optimal local partial ranks. This remains true after permuting axes and after adding the concurrent overmarked-square local theorem.

The specific adaptive monomial detector used in the compressed-core route has a separate obstruction at exactly these widths. Its degree condition is

\[
s\ge\gamma+3,\qquad s=(a-1)/2,
\]

so it requires `gamma<=(a-7)/2`. At a critical point count, however,

\[
\gamma\ge\frac{C}{D},\qquad
C=a(a-2)^2,\quad D=a+2m-2.
\]

At m=a² the exact difference is

\[
\boxed{\frac{a(a-2)^2}{2a^2+a-2}-\frac{a-7}{2}
=\frac{5a^2+17a-14}{2(2a^2+a-2)}>0\quad(a\ge3).}
\]

Thus the present degree condition fails at m=a² even if the scalar slice cost were reduced further. Improving `3gamma+2` by itself cannot make this particular monomial argument cover those widths. This is a statement about the displayed construction, not a counterexample to Friedland or an obstruction to the full intrinsic Borel family.

## Consequence for the continuation

A next general proof must change at least one of these mechanisms: the monomial interpolation/degree condition, the way unused support directions are reserved, or the interaction of full points across pure first-factor groups. The relaxed-core repairs show that exact expected core dimension is not mandatory, but the actual core bound must still be compared with the available critical slack. A parameter count without that comparison is insufficient.

The new intermediate graph theorem may supply additional seeds and divisor classes, and the concurrent overmarked-square theorem supplies distinct t>c inputs. Their common-factor rank conditions and exact ceiling intervals must be preserved when combining them. Neither their tested examples nor their local expected dimensions justify a universal mixed-arm injectivity claim.

The formula above is an elementary consequence of the already proved critical-count identity. It adds no assumption to the completed theorems in PROOF.md and makes no claim that every previously recorded method fails at these formats.
