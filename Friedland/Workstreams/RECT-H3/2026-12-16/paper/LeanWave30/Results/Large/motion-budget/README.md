# Simultaneous effective motion rank and exact gauge budget

UniformMotion29 proves one common generic rank m = dim J_i at every
label for the actual projected kernel-component spaces J_i from
ErasedSpan29. This is not an identification with a larger Hessian
radical. KernelBudget29 uses the same-relation recovery to inject the
literal addition kernel into two scalar coordinates per label and
the projected components on r-c labels. With ν the codimension of the
Jacobian image the resulting bound is σ+ν <= (r-c)m, with no gauge
lost or estimated from a scalar routing count.

MotionObstruction29 proves that every strict grid failure implies
0 < m <= H < E, m+2 <= a+b, H <= (r-c)m, σ < (r-c)m, and fails all
the numerical PlaneTest28(a,b,c,H,d) for d <= m. In particular
grid_of_motion_tests29 has a purely numerical covering premise.
The covering premise is NOT known for all formats; for instance the
test needs H+ρ <= p*d with p <= a. There is no claim of closing H3.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
with project modules of INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
