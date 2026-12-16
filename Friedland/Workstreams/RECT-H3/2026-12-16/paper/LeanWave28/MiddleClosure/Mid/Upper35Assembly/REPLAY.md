# Replaying the endpoint proof
Use Lean 4.33.1 and the same mathlib build (0df444a360eaa60ab8c11dca51a86af692955474).
Prepare the flat H3 dependencies in LEAN_PATH first. See EXTERNAL_INPUT_SHA256
for exact immediate external Lean source identities. In particular use the
Wave27 shared SplitBatch27 and SplitGridBatch27 modules, Wave26 Split26
geometric realization, prior MidSpareCritical and PencilWideGate. No numeric
program is trusted: split_batch_proof is merely a proof-term emitter for
constructors, and the kernel checks the type, child compatibility and
critical ranks. The final row equality uses decide +kernel.

In a fresh directory, run:

    sha256sum -c SHA256SUMS
    python3 unpack.py
    sha256sum -c INPUT_SHA256
    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
    done < ORDER

Each .log is the observed original compilation with wall time, maximum resident
set and axiom prints. BINARY_SHA256 identifies that build only; cached binary
hashes can depend on path. A separate independent replay may be run with
leanchecker -v on each named module in order. No official checker acceptance
or unrecorded independent replay is claimed.

For an independent module-level replay of the attached leanchecker
transcripts, collect the flat dependencies and rebuilt objects in one
directory with LEAN_NUM_THREADS=1. Arithmetic-only U35 modules require
KernelBool, NineSplitRoute25, PacketLowerAtlas and SplitBatch27 but no
mathlib. Geometric endpoint modules also need the full geometry path.
Run leanchecker -v on each module named in REPLAY_BINARY_SHA256, omitting
the .olean extension. Each recorded transcript has exit 0.

## One complete Upper35 replay

Use unpack.py in each Upper35 row packet (13; 14-15; 16; 17; 18;
19-20; 21-22; 23; 24) and this 13-to-24 assembly. Copy their unpacked
Lean sources into a single flat directory. Include the matching input
manifests, ALL_UPPER35_ORDER and check_dag.py from this directory. Do
not include newly named duplicates, or the intermediate 13-to-15 and
13-to-18 terminal modules, in the minimal target build. Compile each
named prerequisite in ALL_UPPER35_EXTERNAL_INPUT_SHA256 together with
its usual earlier dependencies. Then in that directory run:

    sha256sum -c ALL_UPPER35_INPUT_SHA256
    python3 check_dag.py . > audit.log
    cmp audit.log check_dag.log
    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
    done < ALL_UPPER35_ORDER

For additional module-level kernel replay use leanchecker -v "$m" on
each built module, once per process. The historic binary hashes are for
traceability only; changing build paths may change output identities.
