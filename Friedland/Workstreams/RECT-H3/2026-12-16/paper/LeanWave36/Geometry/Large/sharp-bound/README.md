# Sharp movement inequality and its first numerical consequences

SharpBound33 charges all projected genuine relations in the compatible
space of a maximal word. For the critical rank r (not the separate
quantities named R in transfer constructions) the rank-nullity estimate is

    r(a+b+c−2) + cH ≤ rank(J) + Hw + rM,  w = L−M.

Indeed c copies of the word span occur in the range of the compatible
map by exact third-coordinate derivatives. Its kernel additionally
contains the whole genuine projected kernel by the pencil, with only
two scalar gauges lost at each mark. This counts kernel and image of
the *same* map. Erasing c labels by independent third marks bounds
H+c≤r. Thus every strict failure with c≥L yields a single maximal
equivariant word and simultaneous ranks H,M satisfying

    w(r−H)<c(E−H),  H+w<E,  2(E−H)≤w(w+1),
    2≤w<c,  2(r−E)<(w+1)(c−w),
    floor(2(r−E)/c) ≤ w.

The critical slack has not been assumed zero. No upper bound that
rules out every feasible contact dimension follows from these
inequalities alone.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
