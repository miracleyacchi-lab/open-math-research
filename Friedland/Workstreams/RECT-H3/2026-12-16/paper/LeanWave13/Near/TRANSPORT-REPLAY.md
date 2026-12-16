# Rectangular H3 first-gap transport: arithmetic modules

Source: `FIRST_GAP.md`, §§2–4; signed counts use `c=a+b-1` and `L=a+b-2`.
The budget identity takes prescribed filled-star counts as input and does
not assert polygonal transportation or common realizability. The wide module
assumes the displayed aspect and offset bounds; it does not prove that the
remaining first-gap selector implies those bounds.

1. Compile FirstGapTransportBudget.
2. Compile FirstGapTransportWide.

Both modules require Lean 4.33.1 with the matching mathlib environment.
Outstanding gates: integer triples/pairs with bounded monotone support,
matching the unique forbidden pair by type-preserving placement, geometric
simultaneous realizability in the original parameter family, and small-width
first-gap certificate integration. No H3 claim follows from the identities alone.
