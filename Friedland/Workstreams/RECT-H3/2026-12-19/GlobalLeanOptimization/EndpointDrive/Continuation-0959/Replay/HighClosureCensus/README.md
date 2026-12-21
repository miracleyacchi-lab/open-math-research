# Case 3a high consumer: active Wide/Direct/All-Four import edges

Baseline git f4f947b24f51c7b5c1c436e8b62f2686cd81392a.
Toolchain: Lean 4.33.1; frozen split high Valid and official old root
artifact pins in ACTIVE_INPUT_SHA256SUMS. Run any script with Python 3 from
the restored workspace root. No Lean was called by these audits.
Local source selection prefers SHA-matching sealed module artifacts,
then active source, then a fallback; all graphs showed zero missing.
Raw bytes include .olean, private/server, IR and IR sig when present.
Here all edge deltas are ordinary project .olean only. These sizes are
not memory/RSS nor evidence of a verification outcome.

- Wide → DirectFour: 22 / 6,161,256 B.
- DirectFour → AllFour: 37 / 11,802,144 B.
- DirectFour → a=4 all alone: 32 / 11,035,560 B.
- DirectFour → a=5 equality alone: 26 / 8,290,032 B.
- DirectFour → a=5 short only: 16 / 5,923,704 B.
- DirectFour → a=5 (b≥29) only: 9 / 2,296,424 B.
