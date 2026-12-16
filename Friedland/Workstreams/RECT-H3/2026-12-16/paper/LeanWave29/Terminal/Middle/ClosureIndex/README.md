# Historical dependency identities

For the MiddleFinal28 terminal, PROJECT_ORDER lists the source-resolved
project dependency closure (excluding toolchain/Mathlib). PROJECT_IMPORTS.tsv
records direct project imports with dependencies listed first, one module
per row, in the same order. Source and object hashes are split into chunks
of at most 350 entries. These are provenance checks, not proof imports or
evidence of a new full upstream build. The observed objects were selected
by the build search order; where available, sources adjacent to the
objects were preferred over stale source-only variants. The separate
terminal replay used the same files through an isolated search path.
For an equivalent historical flat artifact directory, use:

    sha256sum -c SHA256SUMS
    cat PROJECT_SOURCE_SHA256.* | (cd /path/to/flat-artifact-directory && sha256sum -c -)
    cat PROJECT_OBJECT_SHA256.* | (cd /path/to/flat-artifact-directory && sha256sum -c -)

A fresh elaboration may have different object hashes. No claim of
independent proof checking of every archived object is made here.
