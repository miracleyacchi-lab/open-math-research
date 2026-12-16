# Literal early exception (14,29,35) with degree reflection

The checked terminal theorem
`RectangularH3.OrbitFixed28.reflected_grid_14_29_35 : GridSpan 14 29 35 187`
has no geometric hypotheses. The critical label count is 187 =
11 × 17. The 17 mixed-radix character classes are paired by the
involution h ↦ 14209−h (mod 17). The 9 representatives
[0, 1, 2, 3, 4, 5, 6, 7, 15] have literal right inverses over GF(2) checked by kernel reduction.
Every other block is obtained by reversing all coordinate axes using
the independently verified OrbitFreeRev32, without another inverse.
The full fin_cases join is verified in Lean. The earlier orbit results
transfer independent nonvanishing conditions to a simultaneous complex
specialization and then to the official grid; a common finite-field
specialization is not assumed.

This is one literal case, not a whole-band proof. The optional generator
uses the earlier character-tools/orbit_data28.py and chunk28.py. To
reproduce the Lean sources in a new scratch directory on Python 3:

    python3 ../rev32.py /path/to/character-tools .. 14-29-35

The included seed log lists all the original numerical candidates;
only the indicated representatives are actually inputs to this proof.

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
