With the matching project and dependency .olean files rebuilt on
LEAN_PATH (Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474):

    export LEAN_NUM_THREADS=1
    for pair in Pencil28Pair?.txt; do
      PENCIL_REPLAY_LIST="$PWD/$pair" lean -j1 -M3500 -DwarningAsError=true ReplayUpper35Pencil.lean || exit 1
    done

The driver is the Upper34 replay driver with its roster variable
renamed. Object hashes identify the local build, not necessarily a
rebuild elsewhere. For the graph comparison, passing the corresponding
Narrow, Upper35, and exact terminal assembly directories, run:

    python3 dualgraph.py narrow wide assembly13to24

GRAPH_INPUT_SHA256 names the exact input manifests for that comparison.
