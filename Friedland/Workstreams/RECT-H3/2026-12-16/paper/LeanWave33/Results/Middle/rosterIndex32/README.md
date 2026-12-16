# Project import inventory for Early32Roster

The terminal and all project-only imports resolved from its Lean source
header are listed in PROJECT_ORDER in dependency-first order. Each line in
PROJECT_IMPORTS.tsv contains one module followed by its direct project
imports. Lean, Std, Mathlib and toolchain packages are external. Pin Lean
4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The source inventory prefers a source file beside the actual selected
object. For split source/build paths, SEPARATE_SOURCES lists exceptions
for which the source was resolved separately in search order. The object
manifest identifies the exact local build, not a requirement that fresh
elaboration reproduce the object bytes. This provenance audit neither
replays every imported kernel proof nor discharges any assumption.

From this directory, with the previous build search path and a fresh
destination directory that does not exist:

    sha256sum -c SHA256SUMS
    python3 closure32.py Early32Roster /path/to/new-directory
    diff PROJECT_ORDER /path/to/new-directory/PROJECT_ORDER
    diff PROJECT_IMPORTS.tsv /path/to/new-directory/PROJECT_IMPORTS.tsv

For a flat source/object package with the same revisions:

    cat PROJECT_SOURCE_SHA256.* | (cd /path/to/flat/package && sha256sum --quiet -c -)
    cat PROJECT_OBJECT_SHA256.* | (cd /path/to/flat/package && sha256sum --quiet -c -)

Use the separate shortPlateau32 packet for the Lean source, actual theorem,
external assumptions remaining on the right of the equivalence, and the
terminal axiom audit. The five short seeds alone are not a proof of H3.
