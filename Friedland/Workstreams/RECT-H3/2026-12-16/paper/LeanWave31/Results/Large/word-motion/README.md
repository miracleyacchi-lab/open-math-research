# Common-motion count for a single kernel word

Let Y_i in T_i span S in V, with dim S = H and dim((T_i+S)/S) ≤ w.
A compatible velocity tuple v_i belongs to ∏ T_i and arises modulo S from
ONE linear D : V → V/S via D(Y_i) = v_i mod S. Its dimension is bounded by

    H·w + ∑_i dim(T_i ∩ S).

Proof: select an actual Y-basis. Evaluation of v modulo S on that basis
costs ≤ H·w. In its kernel D vanishes on the entire span, so all v_i lie
in T_i ∩ S. No independence or generality of the T_i is required.

If A maps the tuple space to V^c, kills a nonzero Y, and hits every
single-coordinate copy of every Y_i on compatible velocities, then

    c·H < H·w + ∑_i dim(T_i ∩ S).

The strict inequality charges Y itself in the compatible kernel. The
linear statement holds over arbitrary fields. For the H3 application,
the single-coordinate preimages and common D must still be provided by
actual derivatives, not merely assumed as rank inputs.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3130 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
