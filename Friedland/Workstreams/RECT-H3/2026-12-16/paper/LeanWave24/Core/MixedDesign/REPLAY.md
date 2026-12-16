Build using Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474, on the previous verified Wave 22/23 packages. Place prior build outputs on LEAN_PATH. Direct source pins are in INPUTS.sha256.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M6000 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
      leanchecker -v "$m" || exit 1
    done <ORDER

SteinerDesignLaw24 compiled with warning-as-error and passed the standard-axiom audit. An independent receipt had not landed at this snapshot.

SteinerMixedPowers24 compiled with warning-as-error and passed the standard-axiom audit. An independent receipt had not landed at this snapshot.

SteinerMixedGate24 compiled with warning-as-error and passed the standard-axiom audit. An independent receipt had not landed at this snapshot.
