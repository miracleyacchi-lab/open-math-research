# Wave 16. Short third axis, a = 8

Checked new GridSpan seeds: 8_24_27, 8_28_30.

Use the same Lean 4.33.1 mathlib environment with all Wave 15 checked
prerequisites (in particular CompactHexTree, InlineReduced15, PackedLabels,
PackedLabelsGrid and Wave15EightAfterFour/Region) in LEAN_PATH. The source
digest and recursive dependency digest are in DEPENDENCIES.json. The latter
combines each file's source digest with the ordered names and recursive
digests of direct imports; library nodes use the pinned toolchain.

```sh
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r m; do
  cap=3400; case "$m" in Wave16Eight*) cap=3850;; esac
  lean -DwarningAsError=true -j1 -M"$cap" --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
done < ORDER
```

Run one process at a time. Each JSON contains untrusted binary factor
coordinates. The old pairing identity, label selectors, coefficient bit
widths and right-inverse products are checked inside Lean, not inferred
from an external rank computation. The higher seeds verify all labels
simultaneously in one packed word per axis slice. The module names
ending in Cache denote one-time bounds on the inverse, not large auxiliary
matrices. The strict all-parameter H3 theorem is not claimed.

The 8_24_27Base log also contains two messages from a preceding, unrelated
Wave 15 integration wrapper that retried the integration with a higher
memory cap. Its compiler line and the checked Q8_24_27_old declaration
follow those messages. The integration reruns and their successful logs
are in the Wave 15 capsule. The source files have not been altered.
