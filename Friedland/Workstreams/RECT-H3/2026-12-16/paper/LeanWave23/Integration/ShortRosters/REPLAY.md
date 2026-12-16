# Exact short-axis reductions

Use Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the pinned Wave22 commit e955d67edd514a8915cc89b6e0694d4e329201ec. With those project-generated import roots on LEAN_PATH, compile in order: NineOddGapTwo23, Wave23SmallExact, NineOddBandRouting23. InspectNineBands23 is diagnostic, not used by theorem proofs.

The exact global reduction first removes the three Wave22 verified literals. The a=9 short list has 8 keys, a=11 has 57 and a=12 has 69 at this stage. For odd b and c=b+2 the proof closes b<63 and reduces the whole parity class exactly to the seed (9,63,65). The gap-three and gap-four odd routes are each exact equivalences to two explicitly named seeds, not assumed proofs.
