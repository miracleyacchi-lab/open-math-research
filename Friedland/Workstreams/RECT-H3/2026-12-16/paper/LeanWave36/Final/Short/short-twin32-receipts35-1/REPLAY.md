Ordinary local Lean arithmetic receipts for shape (10,133,136).

Exactly 1 of 47 explicit character proofs passed, not
all 93 character proofs. The complementary indices require the terminal
reflection argument. No common grid or roster deletion is claimed here.
See PROGRESS.json for precise membership; no Python calculation counts
as a Lean proof.

Use the exact companion short-twin133-tools32 bound in BASE_SHA256. Follow its
README to generate the candidate sources. From the generated directory
check this checkpoint's SOURCE_SHA256. Build only in this ORDER after
checking the three arithmetic inputs in INPUT_SHA256 (when applicable).
Lean 4.33.1; mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

    while read -r m; do lean -j1 -M1250 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < /path/to/this/ORDER

The objects in OBJECT_SHA256 identify this machine's build. This is
not a full independent dependency replay or official submission check.
