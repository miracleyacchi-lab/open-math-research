# Stable pure arms and the exact-core extension

Lean 4.33.1, after WideSparse33: compile WideBand34, WideArm34,
WideCores34. The last imports WideArithmetic29, SplitGridBridge26 and
PlateauEndpoint as well. Per-module build log excerpts through each
checked marker; the independent replay logs are separate.

Poles.arm_general: for all naturals a≥2, 0<b≤a, p≥b, y≥c,
abc≤by+cp imply Split26.NatRealized a b c 0 0 y p. This is a
geometric result on genuine B- and C-arms with arbitrary c, not a
hypothesis on rank. The reduction arm_reduced allows both b and c to
be unbounded when a common factor of b and p can first be removed to
give a width ≤a. All parameters may be chosen independently subject
to these inequalities.

Write D+p=ab, D=kb+u. First peel k−1 A rows. If k+u+1≤a use
WideSparse33. Otherwise write p=jb+v with j=a−k−1, v=b−u. On a
C-residual of width d≤b transpose B,C: the new residue is floor(vd/b)
≤v≤k, hence the direct bound holds. Split off any number of b-wide
C blocks without rounding and use that residual theorem. When D<b,
one whole Y row and a−1 C rows suffice.

Core.extend, chart_two, grid_two are generic composition theorems,
not an assertion of the cores. For 0<q≤a, q≤p≤qa−q, two actual
marked charts at sizes t>0 and t+1 suffice for all n≥t(t−1) whose
global budget R=pn accommodates both. At size i the core uses
NatRealized a (qi) w (pi) 0 y 0 with pi+y≤R and
(qa−p)w=p(a−2)+q(pi+y). Every C-width with
(qa−p)c≤p(a−2)+qR is thereby covered. There is no list of individual
residues of c modulo q.
