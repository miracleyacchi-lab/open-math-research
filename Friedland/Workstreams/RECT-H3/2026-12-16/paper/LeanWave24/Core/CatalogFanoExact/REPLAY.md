# Fano-product selector and exact Wave24 residual
The Wave24 continuation baseline was verified at GitHub commit ab0c1af4e7d4dfe60869397bb91417b8302d1654. Use Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with prior checked Wave22 and Wave23 builds on LEAN_PATH. Direct source inputs are pinned in INPUTS.sha256. The previous Wave23 catalog kernel package has SHA256SUMS d283ed221bf6e274f77813e641c0709fa426ce72cd5182a778afcdfb868b44c5 and its extended atlas package 12e7d3eb2b7e39a03dbab600921e0d2e86b940649f3ded5582e94a543a8d5587.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M6000 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

Each included file passed Lean, printed standard-axiom audit and separate leanchecker replay. The previously pending maximum Fano power selector now has its actual independent receipt. No compile or checker claim for unopened external dependencies or the final official submittal is made.

The geometry uses Steiner laws coordinatewise to get every 7^(k+1) head order; the largest admissible one is checked via an integer logarithm. The optimality statement concerns that family's sufficient budget test and not arbitrary GridSpan.

The exact with_fano24 can be applied to any prior equivalent condition with arbitrary small S and arbitrary catalog K. with_extended_fano24 adds the earlier eight finite orders and the Fano gate directly to the Wave22 exact combined residual. These theorems preserve arbitrary substitutions for the small branch, and remove only verified points in the larger short, near and long branches. The open residual is not claimed closed.
