# High-rate cutoff: a≥q·s+2, with no extra width gate

Let Strict a b c hold, R be expected, qR=(q+s)c, s≥q≥4.
For coprime q,s and a≥q·s+2, high_rates proves GridSpan a b c R.
No extra lower bound on b is required. For q|c the sharper progression
version just uses e≥1, a=e·s+2+qk and b≥2s+2, so in particular the
width follows automatically if b≥2a. This cost is sufficient only.

Proof: use WideDilation36 and WideSymmetricFinal36. Select the least
positive residue solving e·s≡a−2 mod q. At e≥2 use unit strips and
allocate the last strip separately. At e=1 a unit strip would violate
the actual arm count: instead the q−2 owner plan uses width-two strips.
When the raw W is below q, add a genuine pure q-column slab before the
height lift. Both branches reach the actual grid, not just the scalar budget.
