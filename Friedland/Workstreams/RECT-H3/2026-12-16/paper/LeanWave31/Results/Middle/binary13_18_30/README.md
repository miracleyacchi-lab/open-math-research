# Literal early exception (13,18,30)

The checked terminal theorem
`RectangularH3.OrbitFixed28.char_grid_13_18_30 : GridSpan 13 18 30 119`
has no geometric hypotheses. The critical label count is 119 =
7 × 17. For each of the 17 mixed-radix character classes, the
proof checks a right inverse over GF(2) for the corresponding block of
the literal tangent matrix. The chunk equalities are kernel reductions.
The imported orbit theorem transfers the independent nonvanishing
conditions to a single complex specialization and then to the original grid.
The proof does not identify a list of separate modular specializations with
a common modular witness. Every mixed-radix degree occurs in the terminal
fin_cases argument.

This is one literal case. It neither discharges another point of the
same rank nor fills the whole early field.

## Replay and scope

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Provide the compiled imports listed in EXTERNAL, with their transitive
dependencies, on LEAN_PATH. Check against DIRECT_SOURCE_SHA256 and the
corresponding earlier receipts. DIRECT_OBJECT_SHA256 records the observed
build, not an assumption that object bytes reproduce across toolchains.
Use an otherwise empty directory for the unpacked files.

    sha256sum -c SHA256SUMS
    mkdir -p replay
    tar xJf Lean.tar.xz -C replay
    cd replay
    sha256sum -c ../SOURCE_SHA256
    sha256sum -c ../LOG_SHA256
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while IFS= read -r m; do
        lean -M4600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ../ORDER

Each archived log is an elaboration/kernel check with the indicated imports
and #print axioms for the listed declarations. No claim of a fresh independent
transitive kernel replay or of acceptance by the official checker is made.
