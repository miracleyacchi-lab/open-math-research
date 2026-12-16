# Full local intersection versus projected motion

Under any strict SpanAt failure the same open carries the ranks
H of the full projected Jacobian-kernel span, m of each projected
kernel component, and M of each whole local tangent intersection.
The two local ranks need not agree. Lifting a projected relation and
then reading it outside c independent third marks proves

    r M <= c H + (r-c) m.

JointPlanes30 obtains simultaneous, independently selected directions
modulo all the omitted radials. LocalExit30 includes the integrated reduction and
keeps the cost L-M even if d < M such directions are used per point.
The cross profile holds at the larger M, not only at m. The resulting
reduction requires a numerical PlaneTest30 for every feasible triple of
ranks; this is not yet an unconditional proof for all parameter triples.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
