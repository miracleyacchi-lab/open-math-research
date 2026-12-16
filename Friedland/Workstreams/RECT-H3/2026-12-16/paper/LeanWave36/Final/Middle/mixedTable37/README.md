# 1,356 mixed and transposed ribbon intervals

The theorem RectangularH3.Middle37.Sample.ribbon_1356 supplies
Strict, the exact original expected value and GridSpan at that
value for **every integer** from lo through hi in a member row.
The proof combines the two actual geometric cells at the reported
shared label count and projects within the certified plateau.
The kernel checks the 1,356 rows and a sum of lengths 10,168 via
counts. This is an explicit selection of supported intervals; it does
not prove completeness of any search or the entire deficit wing.

Optional generator in an empty scratch directory with these scripts:
mkdir -p work regen
python3 extended37.py
cmp pairs37.csv work/pairs37.csv
python3 rows37.py regen
Compare the files in ORDER to the regenerated ones in regen/.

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
