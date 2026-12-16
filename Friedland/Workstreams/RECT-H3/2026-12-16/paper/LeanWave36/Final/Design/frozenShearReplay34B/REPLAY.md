Independent leanchecker replay of 4 Wave34 modules. Use Lean 4.33.1 with the exact sources recorded in INPUTS.sha256 and their original dependency manifests. After compiling the corresponding packets in dependency order run:

    leanchecker -v FoldFinish34
    leanchecker -v FoldComplete34
    leanchecker -v FoldEndpoint34
    leanchecker -v ShearThreeLocal34

All listed modules passed. No claim is made for unlisted dependencies, the full official problem, or checker acceptance.
