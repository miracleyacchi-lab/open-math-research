# Simultaneous owner lifts for a symmetric family

An equivariant space containing the radials and defined generically by
polynomial equations has polynomial sections spanning its projected
local intersection planes. Pair-axis full spark and equivariance imply
the common rank required to select d independent local directions
against any other p-1 owner marks as long as p+d <= b. The choices for
all owners coexist by the generic finite intersection. The single-word
space meets the structural requirements. This does not itself certify
the incidence inequalities attached to a selected tuple of owners.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
