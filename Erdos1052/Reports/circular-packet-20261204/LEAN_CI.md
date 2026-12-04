# Lean CI verification — 2026-12-04

Exact active-root commit: 8f629ac21723aefb17af3c6d0b791512be61f342.
CircularPacketArithmetic.lean blob: a69af5f94116f3a531a14e70085b1e0da1bb354b.
[Run 47262294571](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47262294571), job 144804421275, completed success. Pinned versions and active module coverage, build, explicit root leanchecker (ResearchVerification), axiom audit and verified-commit step succeeded.

Relevant observed log lines:

- circularPacketShift: [propext]
- circularPacketThree: [propext, Quot.sound]
- circularPacketTwo: [propext, Quot.sound]
- circularPacketConstant: [propext, Quot.sound]
- circularPacketAlignedConstant: [propext, Quot.sound]
- 2026-12-04T03:56:19.4756038Z axiom-audit: audited 609 declaration(s) under 'ResearchVerification'; all within the allowlist [propext, Classical.choice, Quot.sound].
- 2026-12-04T03:56:19.5379673Z Verified commit: 8f629ac21723aefb17af3c6d0b791512be61f342

609 is the cumulative audited namespace count, not new theorem count. The five new arithmetic helpers are kernel-verified. The complete circular-packet forest theorem and original H2 remain unformalized and unproved in Lean.

Prior lattice-norm run 47260238959 failed due to deprecated push_neg under warnings-as-errors. Exact replacement commit 050adbba9886e7e476728c0e1c74c6c25c81c46f, source blob 6cd72709ae1d4907193603bcd6a58305c2ac3161. [Run 47261379627](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47261379627) job 144801382480 succeeded, including root replay and axiom audit (600 cumulative declarations). The five prior arithmetic helpers are accepted after repair. No official checker or official submission.

This is a post-archive verification record. The original local archive retains the original local toolchain-unavailable log; the successful remote CI is a separate subsequent verification.
