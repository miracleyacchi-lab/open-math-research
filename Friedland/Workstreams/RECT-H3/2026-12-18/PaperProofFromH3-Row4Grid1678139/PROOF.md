# Proof route for the bounded case

The complete (16,78,139;751) format is verified through the integer grid, with all 16 receivers on one common configuration.

The goal is `GridSpan 16 78 139 (expected 16 78 139)` with the
original grid bound and one tuple of integer marking points chosen
before the target tensor. The rank expression evaluates to 751.
At every receiver the input proves the third-axis incidence conditions,
the ordinary and bank readbacks in the same physical slot order, and
the exact donor-evaluation equality for masked columns. These
conditions feed `catalog_receiver_from_receipt`, which produces the
actual receiver certificate for the fixed roster and split-address
data. The common theorem `catalog_grid_of_receivers` then combines
all certificates for that same roster and passes to the integer grid.
The shared terminal-band definition is essential for the terminal
column checked in the preceding packet; the tail and leading
readbacks alone do not cover it.

No statement here replaces the coverage proof for the other dimensions.
