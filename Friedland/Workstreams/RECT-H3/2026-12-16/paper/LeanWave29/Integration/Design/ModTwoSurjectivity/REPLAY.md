# Replay and scope

1. `sha256sum -c SHA256SUMS`.
2. `python3 FourSmallCert28.py` replays the three fixed compressed 4-plane heads, the 4×4 strip determinant and the exact tiny arithmetic tail. The surrounding all-dimensions argument is in FourSmall28.md, with dependencies FourCompressed28.md, FourPlane28.md and ModTwo28.md. This is a paper argument plus exact computation, not fully formalized.
3. Compile the four Lean files in the order in ORDER (Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474):
       export LEAN_PATH="$PWD:$LEAN_PATH"
       while read -r M; do lean -j1 -M1800 -DwarningAsError=true --root=. -o "$M.olean" "$M.lean"; done <ORDER
       for M in ModTwoCornerCert028 ModTwoCornerCert128 ModTwoCornerCert228; do leanchecker -v "$M"; done
   All three certificates were independently kernel-replayed. They certify exact normalized integer right-inverses of the 15×15 triple chart matrices at scales 84,12,12. They prove no formal link yet to the actual H3 GridSpan condition or the new 4-plane proofs.
4. ModTwoCornerSurj28 provides the kernel-checked surjectivity of all projected
   corner matrices over every characteristic-zero field (including ℂ), via
   the explicit integer adapters and nonzero scalar division.
   Run `leanchecker -v ModTwoCornerSurj28`. This still does not formalize the
   geometric assembly of these projected matrices into GridSpan.
